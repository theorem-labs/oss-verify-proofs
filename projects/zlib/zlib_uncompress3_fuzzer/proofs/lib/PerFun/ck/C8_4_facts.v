(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: F_aintal.v (release lines
   134-144, 146-254; internal_allocator_spec proved from the walk of internal_allocator in zshared/P1.v, with the walk
   of internal_memset there for its call; the section IMemset, imemset_spec and imemset_post removed; addresses written
   as Symbols names), F_afree_iseg.v (release lines 20-37, 39-110, 112-139), F_amalloc_iseg.v (release lines 19-32,
   34-77, 79-89, 91-110, 112-144), F_aput.v (release lines 21-31, 33-66; addresses written as Symbols names),
   F_aqchunk.v (release lines 28-38, 40-127; addresses written as Symbols names), F_aalloc2.v (release lines 17-25, 73),
   F_afree_tail.v (release lines 19-27, 72-80, 105-111, 113-140, 142-156, 158-169, 171-180, 182-198, 200-696; addresses
   written as Symbols names), F_afree_tailR.v (release lines 19-27, 72-80, 100-115, 117-222, 224-504; addresses written
   as Symbols names), F_aalloc3.v (release lines 25-72, 96-107; thread_stats_spec proved from the walk of
   GetCurrentThreadStats in zshared/P1.v; its Ltac band_lin removed; addresses written as Symbols names), F_aalloc.v
   (release lines 24-53), F_adealloc.v (release lines 46-57, 59-131; addresses written as Symbols names),
   F_afree_front.v (release lines 22-30, 54-57, 59-82, 84-331), F_afree_icpt.v (release lines 35-43, 68-75, 77-87,
   89-100, 102-105, 107-123, 125-142, 144-155, 183-200, 202-215, 221-227, 229-249, 251-418; addresses written as Symbols
   names), AFreeRead.v (release lines 23-32, 35, 37-46, 48-50, 52, 54-68, 73-74, 76, 78-80, 82-88, 90-103, 105-110,
   113-117, 119-135, 148-154, 156-187, 190-191, 204-207, 209-214, 216-224, 226-280, 282-283, 285-289, 291-404, 406-461,
   463-472, 474-556), AFreeModelR.v (release lines 14-18, 20-40, 42-58), AFreeModelC.v (release lines 14-26, 28-50,
   52-65, 67-74), F_afree_arep.v (release lines 21-22, 27, 35-59, 62-241; addresses written as Symbols names),
   F_afree_icptR.v (release lines 36-44, 68-79, 81-112, 114-277, 279-430; addresses written as Symbols names); in the 18
   modules made from release files, these sentences that the release texts do not have: 54 Local redefinitions of lia,
   lia3 and tlia that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in all 18 modules); 90
   Local redefinitions that set the tactic hooks transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in
   back to their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 18 other Local
   redefinitions, of transport_chunks, each with the body that a release file gives that tactic, but with names in each
   body written with a longer module path in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 99
   lemmas, 67 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in those modules, besides the Requires of ZArithSel, 220 Require, Import and Export sentences that the release
   texts do not have (66 Import sentences of modules of the merged ck/ files (for example Import C8_1.ABase
   C8_1.AQConst); 70 release sentences with some of their names only; 71 release sentences (whole, or with only some of
   their names) in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 7 release
   sentences (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 3 Requires of lib/Symbols.v; 2 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 1 other (From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)), in place of 103 of theirs; in the 18
   modules made from release files, against the release texts, leaving out changes only of white space or of these kinds
   (Require, Import and Export sentences; numbers written as Symbols names; Proof using lines; pin_clear steps; and
   Local redefinitions of tactics): 46 new or changed proofs, in the modules F_aintal, F_aput, F_aqchunk, F_afree_tail,
   F_afree_tailR, F_aalloc3 and F_adealloc; 38 new or changed lemma statements, in the modules F_aintal, F_aput,
   F_aqchunk, F_afree_tail, F_aalloc3 and F_adealloc; besides the cited lines, the modules with cited lines copy word
   for word these lines of the same release files (each release line counted once): 72 lines of Require and Import
   sentences; 73 lines of Section, Variable, Variables, Hypothesis, Hypotheses and End sentences; 3 lines of Let
   definitions; 18 lines of Unset sentences; 18 lines of Open Scope sentences; and 196 lines of Ltac definitions and
   Ltac redefinitions; outside the cited lines, the modules with cited lines hold 20 release lines whose only change is
   white space (line breaks or indentation), 5 whose only change, apart from white space, is that numbers are written as
   Symbols names, and 71 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (71 lines of Require
   sentences). *)
(* Modified by Theorem Labs, 2026-12: 30 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 16 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; a qualified name that could also
   mean another module has more of its path in front; lines that got too long are broken; 4 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_4.v, SHA-256
   cb3acb962af9d7caff381847b2d58c31be73d6adf82384abc6c5fcebfe84c61a; items without data of ck/C8_4.v; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_4_facts.v,
   SHA-256 10f4af12b4d2732a517d8900d2f81191f30f25e6f0921c69e192012a004f3948; with the module paths of this target. *)
(* 1 module: statements about the program's image that state no address, word or byte of it, from C8_4 (AFreeRead). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_1 C8_1_facts C8_4_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  BothRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  RunConst
  StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general
  BothRuntimeState_general2And3More C7_4_general2 C8_1_general C8_Iface_general.

Module AFreeRead.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl BImg C8_Iface.ABase
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep BothRuntimeState_general.ARepQ
    C8_Iface_general.ARepQ
  C8_Iface.ARepQ C8_1_general.ARepQP BothRuntimeState.ALayout C8_1_general.AFreeRep C8_1_facts.AFreeGeo C8_1.AFreeGeo
  ATypes RunConst STRW_memsetAndRunDraw.RunDraw.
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
Import C7_4_general2.AFreeRead C8_4_general.AFreeRead.
Section Variant.
Context {rc : runConstT}.
Variables (H : aholes) (L : alayout) (st : astate) (X : aconc) (Q : qconc) (m : amem) (s0 : bstate) (c k n b1 ctx : Z)
  (l1 l2 : list xbusy).
Local Abbreviation max_count_24 := (C7_4_general2.AFreeRead.max_count_24 st).
Hypothesis ALO : alayout_ok L.
Hypothesis AR : AREP H L st X m.
Hypothesis AQ : AQUAR_at L st X Q m.
Hypothesis XB : x_busy X = l1 ++ bany s0 c k n b1 ctx :: l2.
Hypothesis NBT : s0 <> BBatch.
Lemma WF : awf L st X. Proof using rc H L st X m AR. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @AR]). exact
  (proj1 AR). Qed.
Lemma CP : qcoupled L st X Q. Proof using L st X Q m AQ. ltac2:(PinC.pin_clear [@L; @st; @X; @Q; @m; @AQ]). exact (proj1
  (proj2 (proj2 (proj2 (proj2 AQ))))). Qed.
Lemma HCKR : 1 <= c < K_NUM_CLASSES /\ 0 <= k < ndist st c.
Proof using rc H L st X m s0 c k n b1 ctx l1 l2 AR XB. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @s0; @c; @k; @n;
  @b1; @ctx; @l1; @l2; @AR; @XB; @WF]). exact (any_range L st X s0 c k n b1 ctx l1 l2 XB WF). Qed.
Lemma other_key : forall y, In y (x_busy X) -> xb_st y <> s0 -> c <> xb_class y \/ k <> xb_slot y.
Proof using rc H L st X m s0 c k n b1 ctx l1 l2 AR XB. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @s0; @c; @k; @n;
  @b1; @ctx; @l1; @l2; @AR; @XB; @WF]).
  intros y Hy Sy. apply (In_X_g X s0 c k n b1 ctx l1 l2 XB) in Hy. destruct Hy as [Hy| ->]; [| cbn in Sy; congruence].
  destruct (Z.eq_dec c (xb_class y)) as [E|NE]; [| left; exact NE]. right. intros K.
  exact (key_fresh_g L st X s0 c k n b1 ctx l1 l2 XB WF y Hy (eq_sym E) (eq_sym K)).
Qed.
Lemma freed_vs_slot24 : forall kk, 0 <= kk < ndist st K_BATCH_CLASS -> (c <> K_BATCH_CLASS \/ k <> kk) ->
  fhm L c k n + 24 <= abatch_addr L kk \/ abatch_addr L kk + 8192 <= fhm L c k n.
Proof using rc H L st X m s0 c k n b1 ctx l1 l2 ALO AR XB NBT. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @s0; @c;
  @k; @n; @b1; @ctx; @l1; @l2; @ALO; @AR; @XB; @NBT; @WF]).
  intros kk KK NE. destruct HCKR as [HC KR].
  pose proof (any_facts L st X s0 c k n b1 ctx l1 l2 XB WF NBT) as (N0 & FIT0 & _).
  pose proof (chunk_geo L st X c k n ALO WF HC KR (proj1 N0) FIT0) as (_ & _ & G3 & G4 & _ & G6 & _ & _ & _ & _ & _ & G12 & _ & G14).
  pose proof (slots_sep_any L st X c k K_BATCH_CLASS kk ALO WF HC (K24) KR KK NE) as D.
  rewrite size_of_class_24 in D. unfold fhm, abatch_addr. generalize D G3 G4 G6 G12 G14. clear. intros. lia.
Qed.
Lemma cnt24_le16 : c_count (get_cls st K_BATCH_CLASS) <= 16.
Proof using rc H L st X m AR. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @AR; @WF]).
  pose proof max_count_24 as MC. pose proof WF as WF0. destruct WF0 as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CNTB & _). lia.
Qed.
End Variant.
End AFreeRead.
