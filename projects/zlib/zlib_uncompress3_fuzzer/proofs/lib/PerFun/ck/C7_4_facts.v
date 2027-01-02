(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_aalloc2g.v (release lines 18-26, 82,
   84-87, 89-104, 106-153, 157-364), F_afree_tail.v (release lines 19-27, 72-80, 105-111, 113-140, 142-156, 158-169,
   171-180, 182-198, 200-696; addresses written as Symbols names), F_afree_tailR.v (release lines 19-27, 72-80, 100-115,
   117-222, 224-504; addresses written as Symbols names), F_aalloc3.v (release lines 25-72, 96-107; thread_stats_spec
   proved from the walk of GetCurrentThreadStats in zshared/P1.v; its Ltac band_lin removed; addresses written as
   Symbols names), F_aalloc.v (release lines 24-53), F_aalloc3g.v (release lines 25-39, 41-52, 54-73, 75-89, 113-124,
   126-292), F_adealloc.v (release lines 46-57, 59-131; addresses written as Symbols names), F_afree_front.v (release
   lines 22-30, 54-57, 59-82, 84-331), F_afree_icpt.v (release lines 35-43, 68-75, 77-87, 89-100, 102-105, 107-123,
   125-142, 144-155, 183-200, 202-215, 221-227, 229-249, 251-418; addresses written as Symbols names), AFreeRead.v
   (release lines 23-32, 35, 37-46, 48-50, 52, 54-68, 73-74, 76, 78-80, 82-88, 90-103, 105-110, 113-117, 119-135,
   148-154, 156-187, 190-191, 204-207, 209-214, 216-224, 226-280, 282-283, 285-289, 291-404, 406-461, 463-472, 474-556),
   AFreeModelR.v (release lines 14-18, 20-40, 42-58), AFreeModelC.v (release lines 14-26, 28-50, 52-65, 67-74),
   F_afree_arep.v (release lines 21-22, 27, 35-59, 62-241; addresses written as Symbols names), F_afree_icptR.v (release
   lines 36-44, 68-79, 81-112, 114-277, 279-430; addresses written as Symbols names), F_afree_null.v (release lines
   27-29, 31-57, 59-70, 72-241); in the 15 modules made from release files, these sentences that the release texts do
   not have: 45 Local redefinitions of lia, lia3 and tlia that first run the hypothesis selection of ZArithSel (a
   Require of ZArithSel in all 15 modules); 75 Local redefinitions that set the tactic hooks transport_after_call,
   zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the
   Defaults_ modules of ck/C7_1.v; 30 other Local redefinitions, of transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (15 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 86
   lemmas, 66 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in those modules, besides the Requires of ZArithSel, 118 Require, Import and Export sentences that the release
   texts do not have (54 Import sentences of modules of the merged ck/ files (for example Import C7_1.ABase); 59 release
   sentences with some of their names only; 3 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 1 other (From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Export ATypes)), in place of 24 of theirs; in the 15 modules
   made from release files, against the release texts, leaving out changes only of white space or of these kinds
   (Require, Import and Export sentences; numbers written as Symbols names; Proof using lines; pin_clear steps; and
   Local redefinitions of tactics): 28 new or changed proofs, in the modules F_afree_tail, F_afree_tailR, F_aalloc3 and
   F_adealloc; 23 new or changed lemma statements, in the modules F_afree_tail, F_aalloc3 and F_adealloc; besides the
   cited lines, the modules with cited lines copy word for word these lines of the same release files (each release line
   counted once): 121 lines of Require and Import sentences; 68 lines of Section, Variable, Variables, Hypothesis,
   Hypotheses and End sentences; 3 lines of Let definitions; 15 lines of Unset sentences; 15 lines of Open Scope
   sentences; and 227 lines of Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited
   lines hold 18 release lines whose only change is white space (line breaks or indentation), and 5 whose only change,
   apart from white space, is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 27 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 13 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   3 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_4.v, SHA-256
   6abb5b3a020d4df9603d435f9e575fbedd825534398245038e5cdeffa5e5c68f; items without data of ck/C7_4.v; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C7_4_facts.v,
   SHA-256 289a255101d953b75779e8c4e1dafd06d47cce4d927daa796e1c47571bc11601; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no address, word or byte of it, from C7_4 (F_aalloc3g,
   AFreeRead). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface C7_1 C7_1_facts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase
  AsanRuntimeState AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require InitMem Cells
  MachineStepsAndNumberGoals LiaTuning RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_13_generalAnd2More
  BothRuntimeState_general
  BothRuntimeState_general2And3More C7_1_general C7_4_general2 C7_Iface_general C8_1_general C8_Iface_general
  KitCore_general.

Module F_aalloc3g.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu InitMem AsanW.AImg AsanW.ABase Cells MachineStepsAndNumberGoals.Step
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast AFreeModelAnd4More.KitCells
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma cb_app2 : forall m A n1 bs1 n2 bs2,
  rw_cells asegs m A [CB n1 bs1] -> rw_cells asegs m (A + Z.of_nat n1) [CB n2 bs2] ->
  rw_cells asegs m A [CB (n1 + n2) (bs1 ++ bs2)].
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n1 bs1 n2 bs2 H1 H2.
  assert (H : rw_cells asegs m A ([CB n1 bs1] ++ [CB n2 bs2])).
  { apply rw_cells_app. split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  cbn [app] in H. eapply rw_cells_recast; [exact H | | |].
  - destruct H1 as [[[W1 _] _] _]. destruct H2 as [[[W2 _] _] _]. cbn in W1, W2 |- *. rewrite length_app. repeat split; lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.
End F_aalloc3g.

Module AFreeRead.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl AsanW.AImg AsanW.ABase
  KitCore_general.ABase C8_13_generalAnd2More.AsanRuntimeState_general.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep AsanRuntimeState.ARep
  BothRuntimeState_general.ARepQ C7_Iface_general.ARepQ C8_Iface_general.ARepQ C7_Iface.ARepQ C8_1_general.ARepQP
  AsanRuntimeState.ALayout C7_1_general.AFreeRep C8_1_general.AFreeRep C7_1_facts.AFreeGeo C7_1.AFreeGeo ATypes
  RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C7_4_general2.AFreeRead.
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
Lemma WF : C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L st X. Proof using rc H L st X m AR.
  ltac2:(PinC.pin_clear [@rc; @H; @L;
  @st; @X; @m; @AR]). exact
  (proj1 AR). Qed.
Lemma CP : qcoupled L st X Q. Proof using L st X Q m AQ. ltac2:(PinC.pin_clear [@L; @st; @X; @Q; @m; @AQ]). exact (proj1
  (proj2 (proj2 (proj2 (proj2 AQ))))). Qed.
Lemma HCKR : 1 <= c < K_NUM_CLASSES /\ 0 <= k < ndist st c.
Proof using rc H L st X m s0 c k n b1 ctx l1 l2 AR XB. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @s0; @c; @k; @n;
  @b1; @ctx; @l1; @l2; @AR; @XB; @WF]). exact (C7_1_general.AFreeRep.any_range L st X s0 c k n b1 ctx l1 l2 XB WF). Qed.
Lemma other_key : forall y, In y (x_busy X) -> xb_st y <> s0 -> c <> xb_class y \/ k <> xb_slot y.
Proof using rc H L st X m s0 c k n b1 ctx l1 l2 AR XB. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @s0; @c; @k; @n;
  @b1; @ctx; @l1; @l2; @AR; @XB; @WF]).
  intros y Hy Sy. apply (In_X_g X s0 c k n b1 ctx l1 l2 XB) in Hy. destruct Hy as [Hy| ->]; [| cbn in Sy; congruence].
  destruct (Z.eq_dec c (xb_class y)) as [E|NE]; [| left; exact NE]. right. intros K.
  exact (C7_1_general.AFreeRep.key_fresh_g L st X s0 c k n b1 ctx l1 l2 XB WF y Hy (eq_sym E) (eq_sym K)).
Qed.
Lemma freed_vs_slot24 : forall kk, 0 <= kk < ndist st K_BATCH_CLASS -> (c <> K_BATCH_CLASS \/ k <> kk) ->
  fhm L c k n + 24 <= C7_Iface_general.ARepQ.abatch_addr L kk \/ C7_Iface_general.ARepQ.abatch_addr L kk + 8192 <= fhm L
    c k n.
Proof using rc H L st X m s0 c k n b1 ctx l1 l2 ALO AR XB NBT. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @s0; @c;
  @k; @n; @b1; @ctx; @l1; @l2; @ALO; @AR; @XB; @NBT; @WF]).
  intros kk KK NE. destruct HCKR as [HC KR].
  pose proof (C7_1_general.AFreeRep.any_facts L st X s0 c k n b1 ctx l1 l2 XB WF NBT) as (N0 & FIT0 & _).
  pose proof (chunk_geo L st X c k n ALO WF HC KR (proj1 N0) FIT0) as (_ & _ & G3 & G4 & _ & G6 & _ & _ & _ & _ & _ & G12 & _ & G14).
  pose proof (slots_sep_any L st X c k K_BATCH_CLASS kk ALO WF HC (K24) KR KK NE) as D.
  rewrite size_of_class_24 in D. unfold fhm, C7_Iface_general.ARepQ.abatch_addr. generalize D G3 G4 G6 G12 G14. clear.
    intros. lia.
Qed.
Lemma cnt24_le16 : c_count (get_cls st K_BATCH_CLASS) <= 16.
Proof using rc H L st X m AR. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @m; @AR; @WF]).
  pose proof max_count_24 as MC. pose proof WF as WF0. destruct WF0 as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CNTB & _). lia.
Qed.
End Variant.
End AFreeRead.
