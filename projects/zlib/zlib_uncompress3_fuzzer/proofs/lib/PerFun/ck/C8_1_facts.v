(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ABase.v (release lines 18,
   42-47, 79-84, 87, 109, 135-151, 153-170; 3 names not in the release; addresses written as Symbols names), ADepot.v
   (release lines 17-27, 29-31, 36-59, 70-78, 80-86, 90, 92-94, 96-104, 115-116, 118-125, 127-131, 133-136, 138-149,
   151-161, 163-176, 178-191, 193-200, 203-211, 213-219, 221-231, 233-288, 290-295, 297-305, 307-313, 315-316, 318-328,
   330-333, 335-336, 338-361; addresses written as Symbols names), ADepot_tabscan.v (release lines 21-28, 30-46, 49-51,
   54-55, 57-58, 60-68), AKit.v (release lines 18-24, 73-76, 81-88, 90-96, 140-143), AKitQ.v (release lines 17-27,
   29-58, 60-72, 75-88, 90-102, 105-110, 117-141, 143-146, 148-149, 151-152), AProto.v (release lines 37-45, 81-91, 98,
   114-116), AQConst.v (release lines 13-17, 19-24, 27, 29-43; addresses written as Symbols names), ARep.v (its Require,
   Import, Unset and Open Scope lines only), AFrameD.v (release lines 18-19, 21-26, 28-34, 36-44, 52-64, 66-78, 80-82),
   AHeapP.v (release lines 36-37, 39-45, 47-49, 51-52, 54-69, 71-88, 90-104, 106-115, 117-126, 128-134, 136-149,
   151-152, 184-185), ARefill_iface.v (release lines 20-29, 31-35, 37-38, 40-43, 45-48, 51-58, 61-75, 77-93; addresses
   written as Symbols names), ARepQ.v (release lines 20, 22-26, 39-43, 45-47, 50-56, 58-64, 66-69, 71-73, 75-78, 81-85,
   87-91, 96-104, 106-109, 111-117, 119-120, 122), AFreeGeo.v (release lines 28-47, 49-56, 58-67, 70-82, 84-91, 93-97,
   112-120, 122-134), ARepQP.v (release lines 18-19, 21-26, 28-38, 40-55, 57-63, 65-70, 73-81, 83-85, 92-101, 103-113,
   115-122, 124-134, 136-142, 145-150, 152-198), AFreeRep.v (release lines 18-25, 27-35, 39, 43-47, 49-54, 56-66, 68-78,
   80-81, 83-87, 89-95, 97-105, 110-112, 116-120, 122-127, 129-133, 135-145, 147-157, 159-169, 171-172, 174-183,
   185-191, 193-200, 202-242, 247-250, 256-257, 259-268, 270-287, 289-292, 294-335, 338-339, 341-362, 364-416, 426-451,
   453-477, 479-512, 514-523, 526-556, 558-563, 565-574, 576-586, 588-597, 605-619, 621-624, 628-647), AFreeStoreK.v
   (release lines 20-25, 27-35, 55-66, 78-82, 84-86, 88-90, 92-95, 97-102, 104-109, 111-118, 120-124, 132-152, 154-173,
   176-182; addresses written as Symbols names), F_aalloc_s.v (release lines 19-25, 27-50, 52-75, 77-89, 91-102,
   104-119, 121-146; 6 names not in the release; addresses written as Symbols names), F_acache.v (release lines 25-26,
   29-39), F_acache2.v (release lines 24-25, 28-38; addresses written as Symbols names), F_adepot1.v (release lines
   28-34, 40-41, 52, 54-89, 91-105, 109-115, 117-135, 137-150, 187-193, 195-217, 266-277, 279-387, 401-438, 459-461,
   463-500; addresses written as Symbols names), F_adepot.v (release lines 31-44, 46-57, 84-86, 89-135, 167, 169-347,
   350-351, 353; addresses written as Symbols names), F_aunwind.v (release lines 26-37, 39-70, 365-366, 369-380,
   382-462; 9 names not in the release; addresses written as Symbols names), F_aalloc1.v (release lines 25, 27-60,
   62-85, 87-93), F_aunwind2.v (release lines 27-28, 76-152; 9 names not in the release), F_extenddftf2.v (release lines
   29-34, 42-93; 1 name not in the release), F_memset.v (release lines 43-50, 187-200; 1 name not in the release;
   addresses written as Symbols names), F_apoison.v (release lines 30-40, 42-49, 133-164; 1 name not in the release;
   addresses written as Symbols names), F_apoison0.v (release lines 134-141, 143-159, 161-177; 1 name not in the
   release; addresses written as Symbols names); the modules Defaults_ShadowTac, Defaults_Step, Defaults_StepFast,
   Defaults_Tac, Defaults_ZBridge and Defaults_StepF hold copies of the release bodies of tactic hooks, each renamed
   with _default, and of the bodies that Lib/StepFast.v gives step_core and zstep, renamed with _set1, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v (line 52),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 426-440, 620-635,
   637-661, 663-667, 768-790, 887),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/StepFast.v (lines 2350-2351),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Tac.v (lines 904-907),
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines 313-328) and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/LibA/StepF.v (lines 211-246, 300-309, 342-366,
   406), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a
   Require Import of the file it copies from; in the 28 modules made from release files, these sentences that the
   release texts do not have: 72 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in 24 of the 28 modules); 12 Local redefinitions that
   set the tactic hooks zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C8_1.v; 4 release sentences in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local redefinitions); Proof
   using lines on 244 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the
   section variables that its list does not name, but not one that the goal depends on, nor a section Let whose
   hypotheses all stay; in those modules, besides the Requires of ZArithSel, 277 Require, Import and Export sentences
   that the release texts do not have (69 Import sentences of modules of the merged ck/ files (for example Import
   C8_1.ABase); 57 release sentences with some of their names only; 110 release sentences (whole, or with only some of
   their names) in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 7 release
   sentences (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 13 Requires of lib/Symbols.v; 21 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)), in place of 134 of theirs; in the 28
   modules made from release files, against the release texts, leaving out changes only of white space or of these kinds
   (Require, Import and Export sentences; numbers written as Symbols names; module paths of
   asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines; pin_clear
   steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 43 new or changed proofs,
   in the modules F_aalloc_s, F_aunwind, F_aunwind2, F_extenddftf2, F_memset, F_apoison and F_apoison0; 28 new or
   changed lemma statements, in the modules F_aalloc_s, F_aunwind, F_aunwind2, F_extenddftf2, F_memset, F_apoison and
   F_apoison0; 19 other new or changed sentences, in the modules ABase, AKit, F_aalloc_s, F_aunwind, F_aunwind2,
   F_extenddftf2, F_memset, F_apoison and F_apoison0; besides the cited lines, the modules with cited lines copy word
   for word these lines of the same release files (each release line counted once): 173 lines of Require and Import
   sentences; 225 lines of Section, Variable, Variables, Hypothesis and End sentences; 9 lines of Let definitions; 27
   lines of Unset sentences; 33 lines of Open Scope sentences; 236 lines of Ltac definitions, Ltac redefinitions and
   Tactic Notations; and 2 lines of Arguments sentences; outside the cited lines, the modules with cited lines hold 41
   release lines whose only change is white space (line breaks or indentation), and 110 whose only change, apart from
   white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are written as paths of
   asan_agrees_alloc_forced_only (106 lines of Require sentences and 4 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 45 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 26 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the tactic kind starts with kpre_free of that file, through
   the new tactic kpre, in place of its own first step; the lemmas KF_ctx, KF_t, KF_res and KF_obj start with kpre and
   name, for each written range, the hypothesis that keeps it apart (for the list's block and the global list's word,
   one for each of their two cases), with the tactics kws, kw, klst and kgl of that file. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_1.v, SHA-256
   ddcd81843289992ffe585c87c6bdee7e7d89650e3c8419c835a79d5110984a85; items without data of ck/C8_1.v; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_1_facts.v,
   SHA-256 57bc4f0570f3c9b4ca1490404b3f0aa99f7c4ababbc3eb6297c623100804bfee; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no address, word or byte of it, from C8_1 (AFreeGeo,
   AFreeGeo_2). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  BothRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  RunConst
  StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C8_1_general.

Module AFreeGeo.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl_data.AsanCtrl
  AsanCtrl BImg BothRuntimeState_general2And3More.ABase_general.ABase ATypes
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame
  BothRuntimeState.ARepFrame BothRuntimeState.ALayout RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_1_general.AFreeGeo.
Section Slot.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (c k : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis WF : awf L st X.
Hypothesis HC : 1 <= c < K_NUM_CLASSES.
Hypothesis KR : 0 <= k < ndist st c.
Let S := size_of_class c.
Let AB := aslot_addr L c k.
Lemma slot_geo :
     16 <= S <= 65536 /\ S mod 16 = 0 /\ AB mod 16 = 0
  /\ aregion L c <= AB /\ AB + S <= aregion L c + c_allocated_user (get_cls st c)
  /\ c_allocated_user (get_cls st c) <= c_mapped_user (get_cls st c) /\ c_mapped_user (get_cls st c) <= K_FREEARR_OFF
  /\ al_space_beg L <= AB /\ AB + S <= al_space_beg L + K_SPACE_SIZE
  /\ 0x10007fff8000 <= AB /\ AB + S <= ATOP
  /\ aregion L c mod 8 = 0 /\ c_mapped_user (get_cls st c) mod 8 = 0.
Proof using rc L st X c k ALO WF HC KR. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @c; @k; @ALO; @WF; @HC; @KR; @S; @AB]).
  pose proof (size_of_class_facts c HC) as [S1 S2].
  destruct WF as (SBE & PAE & SAL & SLO & SHI & PERC & _).
  destruct (PERC c HC) as (A1 & A2 & A3 & A4 & _).
  pose proof (slot_in_region L st c k ltac:(fold S; lia) ltac:(lia) KR) as (G1 & G2 & G3).
  pose proof (slot_aligned L c k SAL HC) as AL16.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  assert (R8 : aregion L c mod 8 = 0 /\ c_mapped_user (get_cls st c) mod 8 = 0).
  { generalize SAL A4. clear. unfold aregion, K_REGION, K_USER_MAP, K_ALIGN. intros. Z.div_mod_to_equations. lia. }
  assert (RS : al_space_beg L <= aregion L c /\ aregion L c + K_FREEARR_OFF <= al_space_beg L + K_SPACE_SIZE).
  { generalize HC. clear. unfold aregion, K_REGION, K_FREEARR_OFF, K_SPACE_SIZE, K_NUM_CLASSES. change (2^37) with 137438953472. change (2^32) with 4294967296. intros. lia. }
  subst S AB. generalize S1 S2 A1 A2 G1 G2 G3 AL16 SP1 SP2 R8 RS. clear. unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_FREEARR_OFF. intros. repeat split; lia.
Qed.
Lemma slot_sep_objects :
     (al_t L + 4096 <= AB \/ AB + S <= al_t L) /\ (al_ctx L + 65536 <= AB \/ AB + S <= al_ctx L)
  /\ (al_nodes L + 1048576 <= AB \/ AB + S <= al_nodes L) /\ (al_store L + 8388608 <= AB \/ AB + S <= al_store L)
  /\ (al_fake L + 11571200 <= AB \/ AB + S <= al_fake L).
Proof using rc L st X c k ALO WF HC KR. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @c; @k; @ALO; @WF; @HC; @KR; @AB; @S]).
  pose proof slot_geo as (S1 & _ & _ & _ & _ & _ & _ & G7 & G8 & _).
  exact (alayout_slot_disj L AB S ALO G7 G8 ltac:(lia)).
Qed.
End Slot.
Section Chunk.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (c k n : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis WF : awf L st X.
Hypothesis HC : 1 <= c < K_NUM_CLASSES.
Hypothesis KR : 0 <= k < ndist st c.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : rounded_size n + rz_size n <= size_of_class c.
Let S := size_of_class c.
Let AB := aslot_addr L c k.
Let UB := AB + rz_size n.
Let hm := UB - 16.
Lemma chunk_geo :
     hm mod 16 = 0 /\ UB mod 16 = 0 /\ AB + 16 <= UB /\ AB <= hm
  /\ 0x10007fff8000 <= hm /\ UB + rup n 8 <= AB + S /\ AB + S <= ATOP /\ hm + 16 + rup n 8 <= ATOP /\ n <= 65536 /\ n <= Q_MAX
  /\ 0x10007fff8000 <= AB /\ n <= rup n 8 <= n + 7 /\ rup n 8 mod 8 = 0 /\ 8 <= S - rz_size n.
Proof using rc L st X c k n ALO WF HC KR N0 FIT. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @c; @k; @n; @ALO; @WF; @HC;
  @KR; @N0; @FIT; @S; @AB; @UB; @hm]).
  pose proof (slot_geo L st X c k ALO WF HC KR) as (S1 & S2 & AL & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & _).
  pose proof (rz_size_facts n N0) as [RZ1 RZ2]. pose proof (rounded_size_facts n N0) as (RS1 & RS2 & RS3 & RS4 & RS5).
  subst S AB UB hm. generalize S1 S2 AL G1 G2 G7 G8 RZ1 RZ2 RS1 RS2 RS3 RS4 RS5 FIT N0. clear. unfold Q_MAX, rup. intros. Z.div_mod_to_equations. lia.
Qed.
End Chunk.
End AFreeGeo.

Module AFreeGeo_2.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl AsanEmbed BImg ATypes
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame BothRuntimeState.ALayout RunConst
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_1_general.AFreeGeo.
Section Chunk.
Context {rc : runConstT}.
Local Abbreviation slot_geo := (AFreeGeo.slot_geo (rc:=rc)).
Variables (L : alayout) (st : astate) (X : aconc) (c k n : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis WF : awf L st X.
Hypothesis HC : 1 <= c < K_NUM_CLASSES.
Hypothesis KR : 0 <= k < ndist st c.
Hypothesis N0 : 0 <= n.
Hypothesis FIT : rounded_size n + rz_size n <= size_of_class c.
Let S := size_of_class c.
Let AB := aslot_addr L c k.
Let UB := AB + rz_size n.
Lemma chunk_shadow_geo :
     shad UB = shad AB + shlen (rz_size n) /\ 2 <= shlen (rz_size n)
  /\ shlen (rup n 8) = granules n /\ 0 <= shlen (rup n 8)
  /\ shlen (rz_size n) + granules n <= shlen S
  /\ 0x2008fff7000 <= shad AB /\ shad AB + shlen S <= 0x10007fff8000
  /\ shad (aregion L c) <= shad AB /\ shad AB + shlen S <= shad (aregion L c) + shlen (c_mapped_user (get_cls st c)).
Proof using rc L st X c k n ALO WF HC KR N0 FIT. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @c; @k; @n; @ALO; @WF; @HC;
  @KR; @N0; @FIT; @S; @AB; @UB; @hm]).
  pose proof (slot_geo L st X c k ALO WF HC KR) as (S1 & S2 & AL & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & R8 & M8).
  pose proof (rz_size_facts n N0) as [RZ1 RZ2]. pose proof (rounded_size_facts n N0) as (RS1 & RS2 & RS3 & RS4 & RS5).
  subst S AB UB. unfold granules. rewrite !shad_div, !shlen_div.
  generalize S1 S2 AL G1 G2 G3 G4 G5 G6 G7 G8 R8 M8 RZ1 RZ2 RS1 RS2 RS3 RS4 RS5 FIT N0. clear. unfold ASHOFF, rup, K_FREEARR_OFF, K_SPACE_SIZE. intros.
  Z.div_mod_to_equations. lia.
Qed.
End Chunk.
End AFreeGeo_2.
