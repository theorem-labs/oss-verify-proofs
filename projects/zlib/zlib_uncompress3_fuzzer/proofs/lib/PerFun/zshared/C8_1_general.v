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
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AKitAndAProto.v, SHA-256
   e6f9c08fdcd7278fd62bdd43fa1fda3891aa25bd6179ff5130d3e712cc974ed1; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C8_1_general.v,
   SHA-256 90016cf5a3d3714bee3f1a5c90e25213159f8f522dc586ae6291340c3a33fc80; with the module paths of this target. *)
(* 11 modules: definitions, lemmas and tactics that hold no data of the program, from C8_1 (AKit, F_aunwind2, ARepQP,
   AFreeRep, AFreeRep_2, ARefill_iface, AFreeGeo, AKitQ, AFrameD, AFreeStoreK, F_adepot1). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals Tac MemAnd3More Cells RegsEquivAnd2More LiaTuning MachineSteps_MStateAndPropExec RunConst
  StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general C8_Iface_general KitCore_general.

Module AKit.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Common.PropExec StepFAndExecF.ExecF MachineStepsAndNumberGoals.ZBridge
  MachineSteps_MStateAndPropExec.MState asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel KitCore_general.AKit.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma sx32_lit : forall e, -2^31 <= e < 2^31 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof using . ltac2:(PinC.pin_clear []).
  intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2^64) with 18446744073709551616.
  replace (Z.of_N (32 - 1)) with 31 by reflexivity. change (2^31) with 2147483648 in *.
  Z.div_mod_to_equations. nia.
Qed.
Ltac lits :=
  repeat match goal with
  | |- context [sx32 (Z_to_bv 64 ?e)] => rewrite (sx32_lit e) by lia
  | |- context [zx32 (Z_to_bv 64 ?e)] => rewrite (zx32_lit e) by lia
  | |- context [v_lh (Z_to_bv 64 ?e)] => rewrite (sx16_lit e) by lia
  | |- context [zx16 (Z_to_bv 64 ?e)] => rewrite (zx16_lit e) by lia
  | |- context [zxb (Z_to_bv 8 ?e)] => rewrite (zxb_lit e) by lia
  | |- context [sxb (Z_to_bv 8 ?e)] => rewrite (sxb_lit e) by lia
  end.
Ltac if_lit :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in
      replace c with v by (vm_compute; reflexivity); cbv iota
  end.
Lemma land_ones_l : forall y, 0 <= y < 2^64 -> Z.land 18446744073709551615 y = y.
Proof using . ltac2:(PinC.pin_clear []). intros. rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.
Lemma land_ones_r : forall y, 0 <= y < 2^64 -> Z.land y 18446744073709551615 = y.
Proof using . ltac2:(PinC.pin_clear []). intros. rewrite Z.land_comm. apply land_ones_l. assumption. Qed.
Ltac box H := apply Box in H.
Ltac unbox H := destruct H as [H].
Ltac amo_align AMO :=
  try (rewrite AMO; cbv beta iota delta [negb]);
  try (rewrite Z.eqb_refl; cbv iota).
Ltac word_range w H := pose proof (bv_unsigned_in_range 64 w) as H; unfold bv_modulus in H; cbn in H.
End AKit.

Module F_aunwind2.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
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
Import ZArithSel.
Ltac lia_of_F_aunwind2 := gdisp ltac:(first [
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.zify_prune_relevant;
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.LiaTuning.zify_noeuclid_nosat;
  Z.euclidean_division_equations_cleanup; xlia zchecker | Zify.zify; xlia zchecker ]).
End F_aunwind2.

Module ARepQP.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning RegsEquivAnd2More.Frame AsanCtrl
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ
    STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Lemma size_of_class_24 : size_of_class K_BATCH_CLASS = 8192.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma batches_bytes_app : forall l1 l2, batches_bytes (l1 ++ l2) = batches_bytes l1 + batches_bytes l2.
Proof using . ltac2:(PinC.pin_clear []). induction l1 as [|b l1 IH]; intros l2; cbn; [reflexivity| rewrite IH; unfold
  batches_bytes; lia]. Qed.
Lemma batches_bytes_cons : forall b l, batches_bytes (b :: l) = b_size b + batches_bytes l.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma batches_bytes_nil : batches_bytes [] = 0.
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma batches_bytes_lb : forall l, Forall (fun b => Q_BATCH_BYTES <= b_size b) l -> Q_BATCH_BYTES * Z.of_nat (length l) <= batches_bytes l.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|b l IH]; intros HF; cbn [length]; [rewrite batches_bytes_nil; lia|].
  rewrite batches_bytes_cons. inversion HF; subst. specialize (IH ltac:(assumption)). unfold Q_BATCH_BYTES in *. lia.
Qed.
Lemma batches_bytes_In : forall l b, Forall (fun b => Q_BATCH_BYTES <= b_size b) l -> In b l -> Q_BATCH_BYTES <= b_size b <= batches_bytes l.
Proof using . ltac2:(PinC.pin_clear []).
  induction l as [|a l IH]; intros b HF Hin; [destruct Hin|].
  rewrite batches_bytes_cons. inversion HF; subst. pose proof (batches_bytes_lb l ltac:(assumption)) as LB.
  destruct Hin as [<-|Hin]; [unfold Q_BATCH_BYTES in *; lia|]. specialize (IH b ltac:(assumption) Hin). unfold Q_BATCH_BYTES in *; lia.
Qed.
Lemma qaddrs_app : forall L qs1 qs2, qaddrs L (qs1 ++ qs2) = qaddrs L qs1 ++ qaddrs L qs2.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold qaddrs. apply map_app. Qed.
Lemma qlast_app1 : forall L qs q, qlast L (qs ++ [q]) = abatch_addr L (qb_slot q).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold qlast. rewrite qaddrs_app. cbn [qaddrs map]. apply last_last.
  Qed.
Lemma qfirst_app : forall L qs1 qs2, qs1 <> [] -> qfirst L (qs1 ++ qs2) = qfirst L qs1.
Proof using . ltac2:(PinC.pin_clear [@L]). intros L [|q qs1] qs2 NE; [congruence| reflexivity]. Qed.
Lemma last_app_ne : forall {A} (l1 l2 : list A) d, l2 <> [] -> last (l1 ++ l2) d = last l2 d.
Proof using . ltac2:(PinC.pin_clear []).
  intros A l1 l2 d NE. rewrite (app_removelast_last d NE) at 1. rewrite app_assoc, last_last.
  reflexivity.
Qed.
Lemma qlast_app : forall L qs1 qs2, qs2 <> [] -> qlast L (qs1 ++ qs2) = qlast L qs2.
Proof using . ltac2:(PinC.pin_clear [@L]).
  intros L qs1 qs2 NE. unfold qlast. rewrite qaddrs_app. apply last_app_ne.
  unfold qaddrs. destruct qs2; [congruence| discriminate].
Qed.
Lemma qhdrs_length : forall L chs ks, length ks = length chs -> length (qhdrs L chs ks) = length chs.
Proof using . ltac2:(PinC.pin_clear []).
  induction chs as [|ch chs IH]; intros [|k ks] LEN; cbn in *; try lia.
  rewrite length_app, IH by lia. cbn. lia.
Qed.
Lemma qhdrs_cons : forall L ch chs k ks, qhdrs L (ch :: chs) (k :: ks) = qhdrs L chs ks ++ [qhdr L ch k].
Proof using . ltac2:(PinC.pin_clear []). reflexivity. Qed.
Lemma qentries_app : forall bs1 qs1 bs2 qs2, length qs1 = length bs1 ->
  qentries (bs1 ++ bs2) (qs1 ++ qs2) = qentries bs1 qs1 ++ qentries bs2 qs2.
Proof using . ltac2:(PinC.pin_clear []).
  induction bs1 as [|b bs1 IH]; intros [|q qs1] bs2 qs2 LEN; cbn in *; try lia; [reflexivity|].
  rewrite IH by lia. rewrite app_assoc. reflexivity.
Qed.
Lemma disjoint_from_Forall : forall W A n,
  Forall (fun iv => snd iv <= A \/ A + n <= fst iv) W -> disjoint_from W A n.
Proof using . ltac2:(PinC.pin_clear [@W]). induction W as [|[lo hi] W IH]; intros A n HF; cbn; [exact I|]. inversion HF;
  subst. cbn in *. split; [lia| apply IH; assumption]. Qed.
Lemma qcoupled_bslot_busy : forall L st X Q q,
  qcoupled L st X Q -> In q (q_loc Q ++ q_glob Q) ->
  exists b, In b (x_busy X) /\ xb_st b = BBatch /\ xb_class b = K_BATCH_CLASS /\ xb_slot b = qb_slot q.
Proof using . ltac2:(PinC.pin_clear [@L]).
  intros L st X Q q (_ & _ & _ & _ & _ & BS & _) Hin. apply (proj1 (BS (qb_slot q))). apply in_map. exact Hin.
Qed.
End ARepQP.

Module AFreeRep.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl KitCore_general.ABase
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepKit RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import ATypes.
Lemma NoDup_app_l : forall {A} (l1 l2 : list A), List.NoDup (l1 ++ l2) -> List.NoDup l2.
Proof using . ltac2:(PinC.pin_clear [@l1; @l2]). induction l1 as [|a l1 IH]; intros l2 ND; [exact ND|]. inversion ND;
  subst. apply IH. assumption. Qed.
Lemma NoDup_mid : forall {A} (l1 l2 : list A) x, List.NoDup (l1 ++ x :: l2) -> ~ In x (l1 ++ l2) /\ List.NoDup (l1 ++ l2).
Proof using . ltac2:(PinC.pin_clear [@l1; @l2]).
  intros A l1 l2 x ND. pose proof (List.NoDup_remove _ _ _ ND) as [ND' NI]. split; [exact NI| exact ND'].
Qed.
Lemma Permutation_NoDup' : forall {A} (l l' : list A), Permutation l l' -> List.NoDup l -> List.NoDup l'.
Proof using . ltac2:(PinC.pin_clear []). intros. eapply Permutation_NoDup; eassumption. Qed.
Lemma find_app : forall {A} (f : A -> bool) l1 l2,
  List.find f (l1 ++ l2) = match List.find f l1 with Some x => Some x | None => List.find f l2 end.
Proof using . ltac2:(PinC.pin_clear [@l1; @l2]). induction l1 as [|a l1 IH]; intros l2; cbn; [reflexivity|]. destruct (f
  a); [reflexivity| apply IH]. Qed.
Lemma find_app_none : forall {A} (f : A -> bool) l1 l2,
  (forall y, In y l1 -> f y = false) -> List.find f (l1 ++ l2) = List.find f l2.
Proof using . ltac2:(PinC.pin_clear [@l1; @l2]).
  induction l1 as [|a l1 IH]; intros l2 H; cbn; [reflexivity|].
  rewrite (H a (or_introl eq_refl)). apply IH. intros y Hy. apply H. right. exact Hy.
Qed.
Section BusyG.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (s0 : bstate) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
Definition bany : xbusy := mkXBusy c k n s0 b1 ctx.
Hypothesis XB : x_busy X = l1 ++ bany :: l2.
Hypothesis WF : awf L st X.
Lemma any_class : 1 <= c < K_NUM_CLASSES.
Proof using rc L st X s0 c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @s0; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY bany ltac:(rewrite XB; apply in_app_iff; right; left; reflexivity)) as [CL _]. exact CL.
Qed.
Lemma busy_slots_split_g : forall c', busy_slots X c' =
  busy_slots (mkAConc (x_cls X) l1) c' ++ (if c =? c' then [k] else []) ++ busy_slots (mkAConc (x_cls X) l2) c'.
Proof using X s0 c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@X; @s0; @c; @k; @n; @b1; @ctx; @l1; @l2; @XB]).
  intros c'. unfold busy_slots. rewrite XB. cbn [x_busy]. rewrite List.filter_app, map_app. cbn [List.filter].
  unfold bany at 1. cbn [xb_class]. destruct (c =? c'); cbn [map xb_slot]; reflexivity.
Qed.
Lemma key_fresh_g : forall y, In y (l1 ++ l2) -> xb_class y = c -> xb_slot y = k -> False.
Proof using rc L st X s0 c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @s0; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  intros y Hy Cy Ky.
  destruct WF as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC c any_class) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _).
  apply NoDup_app_l in ND. apply NoDup_app_l in ND.
  rewrite busy_slots_split_g, Z.eqb_refl in ND.
  destruct (NoDup_mid _ _ k ND) as [NI _]. apply NI. apply in_app_iff.
  apply in_app_iff in Hy. destruct Hy as [Hy|Hy]; [left|right];
    unfold busy_slots; cbn [x_busy]; rewrite <- Ky; apply in_map; apply List.filter_In; (split; [exact Hy| rewrite Cy; apply Z.eqb_refl]).
Qed.
Lemma busy_of_X_g : forall c' k', busy_of X c' k' = if (c =? c') && (k =? k') then Some bany else busy_of (mkAConc (x_cls X) (l1 ++ l2)) c' k'.
Proof using rc L st X s0 c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @s0; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  intros c' k'. unfold busy_of. rewrite XB. cbn [x_busy].
  destruct (andb (c =? c') (k =? k')) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst c' k'.
    rewrite find_app_none.
    + cbn [List.find]. unfold bany at 1. cbn [xb_class xb_slot]. rewrite !Z.eqb_refl. reflexivity.
    + intros y Hy. apply not_true_iff_false. intros T. apply andb_true_iff in T. destruct T as [T1 T2].
      apply Z.eqb_eq in T1. apply Z.eqb_eq in T2. eapply key_fresh_g; [apply in_app_iff; left; exact Hy| exact T1| exact T2].
  - rewrite !find_app. destruct (List.find _ l1); [reflexivity|]. cbn -[Z.eqb]. rewrite E. reflexivity.
Qed.
Lemma busy_of_X_self_g : busy_of X c k = Some bany.
Proof using rc L st X s0 c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @s0; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]). rewrite busy_of_X_g, !Z.eqb_refl. reflexivity. Qed.
Lemma In_X_g : forall y, In y (x_busy X) <-> In y (l1 ++ l2) \/ y = bany.
Proof using X s0 c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@X; @s0; @c; @k; @n; @b1; @ctx; @l1; @l2; @XB]).
  intros y. rewrite XB. rewrite !in_app_iff. cbn [In].
  split; [intros [H|[H|H]]| intros [[H|H]|H]]; auto.
Qed.
Lemma any_range : 1 <= c < K_NUM_CLASSES /\ 0 <= k < ndist st c.
Proof using rc L st X s0 c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @s0; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  split; [exact any_class|].
  destruct WF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC c any_class) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RANGE).
  apply RANGE. apply in_or_app. right. apply in_or_app. right.
  rewrite busy_slots_split_g, Z.eqb_refl. apply in_or_app. right. left. reflexivity.
Qed.
Lemma any_facts : s0 <> BBatch ->
  0 <= n <= AREQMAX /\ rounded_size n + rz_size n <= size_of_class c /\ 0 <= b1 < 256 /\ Z.land b1 3 = 1 /\ 0 <= ctx < 2^31.
Proof using rc L st X s0 c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @s0; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF; @p]).
  intros NB. destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY bany ltac:(rewrite XB; apply in_app_iff; right; left; reflexivity)) as [_ M]. cbn in M.
  destruct s0 as [p| |]; [| | congruence]; cbn in M.
  - destruct M as (M1 & M2 & M3 & M4 & M5 & M6). repeat split; try assumption; lia.
  - destruct M as (M1 & M2 & M3 & M4 & M5). repeat split; try assumption; lia.
Qed.
End BusyG.
Section Quar.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (p : aptr) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
Definition bfreed : xbusy := mkXBusy c k n (BLive p) b1 ctx.
Definition bquar : xbusy := mkXBusy c k n BQuar b1 ctx.
Definition xquar : aconc := mkAConc (x_cls X) (l1 ++ bquar :: l2).
Hypothesis XB : x_busy X = l1 ++ bfreed :: l2.
Hypothesis WF : awf L st X.
Lemma quar_class : 1 <= c < K_NUM_CLASSES.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY bfreed ltac:(rewrite XB; apply in_app_iff; right; left; reflexivity)) as [CL _]. exact CL.
Qed.
Lemma busy_slots_split : forall c', busy_slots X c' =
  busy_slots (mkAConc (x_cls X) l1) c' ++ (if c =? c' then [k] else []) ++ busy_slots (mkAConc (x_cls X) l2) c'.
Proof using X p c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@X; @p; @c; @k; @n; @b1; @ctx; @l1; @l2; @XB]).
  intros c'. unfold busy_slots. rewrite XB. cbn [x_busy]. rewrite List.filter_app, map_app. cbn [List.filter].
  unfold bfreed at 1. cbn [xb_class]. destruct (c =? c'); cbn [map xb_slot]; reflexivity.
Qed.
Lemma busy_slots_xquar : forall c', busy_slots xquar c' = busy_slots X c'.
Proof using X p c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@X; @p; @c; @k; @n; @b1; @ctx; @l1; @l2; @XB]).
  intros c'. rewrite busy_slots_split. unfold busy_slots, xquar. cbn [x_busy]. rewrite List.filter_app, map_app. cbn [List.filter].
  unfold bquar at 1. cbn [xb_class]. destruct (c =? c'); cbn [map xb_slot]; reflexivity.
Qed.
Lemma key_fresh : forall y, In y (l1 ++ l2) -> xb_class y = c -> xb_slot y = k -> False.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  intros y Hy Cy Ky.
  destruct WF as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC c quar_class) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ND & _).
  apply NoDup_app_l in ND. apply NoDup_app_l in ND.
  rewrite busy_slots_split, Z.eqb_refl in ND.
  destruct (NoDup_mid _ _ k ND) as [NI _]. apply NI. apply in_app_iff.
  apply in_app_iff in Hy. destruct Hy as [Hy|Hy]; [left|right];
    unfold busy_slots; cbn [x_busy]; rewrite <- Ky; apply in_map; apply List.filter_In; (split; [exact Hy| rewrite Cy; apply Z.eqb_refl]).
Qed.
Lemma busy_of_X : forall c' k', busy_of X c' k' = if (c =? c') && (k =? k') then Some bfreed else busy_of (mkAConc (x_cls X) (l1 ++ l2)) c' k'.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  intros c' k'. unfold busy_of. rewrite XB. cbn [x_busy].
  destruct (andb (c =? c') (k =? k')) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst c' k'.
    rewrite find_app_none.
    + cbn [List.find]. unfold bfreed at 1. cbn [xb_class xb_slot]. rewrite !Z.eqb_refl. reflexivity.
    + intros y Hy. apply not_true_iff_false. intros T. apply andb_true_iff in T. destruct T as [T1 T2].
      apply Z.eqb_eq in T1. apply Z.eqb_eq in T2. eapply key_fresh; [apply in_app_iff; left; exact Hy| exact T1| exact T2].
  - rewrite !find_app. destruct (List.find _ l1); [reflexivity|]. cbn -[Z.eqb]. rewrite E. reflexivity.
Qed.
Lemma busy_of_xquar : forall c' k', busy_of xquar c' k' = if (c =? c') && (k =? k') then Some bquar else busy_of X c' k'.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  intros c' k'. rewrite busy_of_X. unfold busy_of, xquar. cbn [x_busy].
  destruct (andb (c =? c') (k =? k')) eqn:E.
  - apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst c' k'.
    rewrite find_app_none.
    + cbn [List.find]. unfold bquar at 1. cbn [xb_class xb_slot]. rewrite !Z.eqb_refl. reflexivity.
    + intros y Hy. apply not_true_iff_false. intros T. apply andb_true_iff in T. destruct T as [T1 T2].
      apply Z.eqb_eq in T1. apply Z.eqb_eq in T2. eapply key_fresh; [apply in_app_iff; left; exact Hy| exact T1| exact T2].
  - rewrite !find_app. destruct (List.find _ l1); [reflexivity|]. cbn -[Z.eqb]. rewrite E. reflexivity.
Qed.
Lemma busy_of_X_self : busy_of X c k = Some bfreed.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]). rewrite busy_of_X, !Z.eqb_refl. reflexivity. Qed.
Lemma In_xquar : forall y, In y (x_busy xquar) <-> In y (l1 ++ l2) \/ y = bquar.
Proof using X c k n b1 ctx l1 l2. ltac2:(PinC.pin_clear [@X; @c; @k; @n; @b1; @ctx; @l1; @l2]).
  intros y. unfold xquar. cbn [x_busy]. rewrite !in_app_iff. cbn [In].
  split; [intros [H|[H|H]]| intros [[H|H]|H]]; auto.
Qed.
Lemma In_X : forall y, In y (x_busy X) <-> In y (l1 ++ l2) \/ y = bfreed.
Proof using X p c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@X; @p; @c; @k; @n; @b1; @ctx; @l1; @l2; @XB]).
  intros y. rewrite XB. rewrite !in_app_iff. cbn [In].
  split; [intros [H|[H|H]]| intros [[H|H]|H]]; auto.
Qed.
Lemma freed_live : (a_live st) !! p = Some (CPrim c n) /\ 0 <= n <= AREQMAX /\ rounded_size n + rz_size n <= size_of_class c
  /\ 0 <= b1 < 256 /\ Z.land b1 3 = 1 /\ 0 <= ctx < 2^31.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY bfreed ltac:(rewrite XB; apply in_app_iff; right; left; reflexivity)) as [_ M]. cbn in M.
  destruct M as (M1 & M2 & M3 & M4 & M5 & M6). repeat split; try assumption; lia.
Qed.
Lemma live_other : forall y p', In y (l1 ++ l2) -> xb_st y = BLive p' -> p' <> p.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  intros y p' Hy Sy ->.
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & UNIQ).
  assert (E : y = bfreed).
  { apply UNIQ; [apply In_X; left; exact Hy| rewrite XB; apply in_app_iff; right; left; reflexivity| rewrite Sy; reflexivity| exists p; exact Sy]. }
  subst y. eapply key_fresh; [exact Hy| reflexivity| reflexivity].
Qed.
Lemma awf_xquar : forall s,
  a_space_beg s = a_space_beg st -> a_ptr_array s = a_ptr_array st -> a_cinit s = a_cinit st -> a_cls s = a_cls st ->
  a_live s = delete p (a_live st) -> a_next s = a_next st ->
  awf L s xquar.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF; @ch]).
  intros s E1 E2 E3 E4 E5 E6.
  pose proof freed_live as (LIVE0 & N0 & FIT0 & B10 & AT0 & CTX0).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  assert (N1x : 1 <= n <= AREQMAX).
  { destruct (BUSY bfreed ltac:(rewrite XB; apply in_app_iff; right; left; reflexivity)) as [_ M]. cbn in M. destruct M as (M1 & _). exact M1. }
  clear N0.
  assert (GC : forall c', get_cls s c' = get_cls st c') by (intros c'; unfold get_cls; rewrite E4; reflexivity).
  assert (MC : forall c', max_count s c' = max_count st c') by (intros c'; unfold max_count; rewrite E3; reflexivity).
  assert (ND' : forall c', ndist s c' = ndist st c') by (intros c'; unfold ndist; rewrite GC; reflexivity).
  unfold awf. rewrite E1, E2, E5, E6.
  split; [exact SBE|]. split; [exact PAE|]. split; [exact SAL|]. split; [exact SLO|]. split; [exact SHI|].
  split.
  { intros c' HC'. rewrite GC, MC, ND', busy_slots_xquar. cbn [x_cls xquar]. exact (PERC c' HC'). }
  split.
  { intros c' HC'. rewrite GC. exact (OUTC c' HC'). }
  split.
  { intros y Hy. apply In_xquar in Hy. destruct Hy as [Hy| ->].
    - destruct (BUSY y ltac:(apply In_X; left; exact Hy)) as [CL M]. split; [exact CL|].
      destruct (xb_st y) as [p'| |] eqn:SY; [| exact M| exact M].
      destruct M as (M1 & M2 & M3 & M3' & M4 & M5). repeat (split; [assumption|]).
      rewrite lookup_delete_ne; [exact M5|]. intros E. symmetry in E. exact (live_other y p' Hy SY E).
    - cbn. split; [exact quar_class|]. repeat (split; [assumption|]). exact CTX0. }
  split.
  { intros p' c' n' H. destruct (N.eq_dec p' p) as [->|NE]; [rewrite lookup_delete_eq in H; discriminate|].
    rewrite lookup_delete_ne in H by congruence. destruct (LIVE p' c' n' H) as (y & Hy & Sy & R).
    apply In_X in Hy. destruct Hy as [Hy| ->]; [| cbn in Sy; congruence].
    exists y. split; [apply In_xquar; left; exact Hy|]. split; [exact Sy| exact R]. }
  split.
  { intros p' ch H. destruct (N.eq_dec p' p) as [->|NE]; [rewrite lookup_delete_eq in H; discriminate|].
    rewrite lookup_delete_ne in H by congruence. exact (FRESH p' ch H). }
  intros y1 y2 H1 H2 EQ [p' S1]. apply In_xquar in H1. apply In_xquar in H2.
  destruct H1 as [H1| ->]; destruct H2 as [H2| ->]; try reflexivity.
  - apply UNIQ; [apply In_X; left; exact H1| apply In_X; left; exact H2| exact EQ| exists p'; exact S1].
  - exfalso. rewrite S1 in EQ. cbn in EQ. discriminate.
  - exfalso. cbn in S1. discriminate.
Qed.
End Quar.
Lemma K24 : 1 <= K_BATCH_CLASS < K_NUM_CLASSES.
Proof using . ltac2:(PinC.pin_clear []). unfold K_BATCH_CLASS, K_NUM_CLASSES. lia. Qed.
Lemma qprim_ids_perm : forall es es', Permutation es es' -> Permutation (qprim_ids es) (qprim_ids es').
Proof using . ltac2:(PinC.pin_clear []). intros es es' P. unfold qprim_ids. apply Permutation_flat_map. exact P. Qed.
Lemma qcoupled_perm : forall L s s' X Q Q',
  qcoupled L s X Q ->
  length (q_loc Q') = length (a_qloc s') -> length (q_glob Q') = length (a_qglob s') ->
  Permutation (qentries (a_qloc s') (q_loc Q') ++ qentries (a_qglob s') (q_glob Q'))
              (qentries (a_qloc s) (q_loc Q) ++ qentries (a_qglob s) (q_glob Q)) ->
  Permutation (map qb_slot (q_loc Q' ++ q_glob Q')) (map qb_slot (q_loc Q ++ q_glob Q)) ->
  q_pend Q' = q_pend Q ->
  qcoupled L s' X Q'.
Proof using . ltac2:(PinC.pin_clear [@L; @X; @Q]).
  intros L s s' X Q Q' (LN1 & LN2 & OK & ND1 & ND2 & BS & PS & NN) L1 L2 PE PB PD.
  unfold qcoupled. cbv zeta. rewrite PD.
  split; [exact L1|]. split; [exact L2|]. split.
  { eapply Permutation_Forall; [apply Permutation_sym; exact PE| exact OK]. }
  split; [eapply Permutation_NoDup'; [apply Permutation_app_tail; apply qprim_ids_perm; apply Permutation_sym; exact PE| exact ND1]|].
  split; [eapply Permutation_NoDup'; [apply Permutation_sym; exact PB| exact ND2]|].
  split.
  { intros k0. rewrite <- (BS k0). split; intros H; (eapply Permutation_in; [| exact H]); [exact PB| apply Permutation_sym; exact PB]. }
  split.
  { intros c0 k0. rewrite <- (PS c0 k0). split; intros H; (eapply Permutation_in; [| exact H]);
      [apply Permutation_app_tail; apply qprim_ids_perm; exact PE| apply Permutation_app_tail; apply qprim_ids_perm; apply Permutation_sym; exact PE]. }
  eapply Permutation_Forall; [apply Permutation_sym; exact PB| exact NN].
Qed.
Lemma qcoupled_add1 : forall L s s' X X' Q Q' c k n b1 ctx (newb : list xbusy),
  qcoupled L s X Q ->
  length (q_loc Q') = length (a_qloc s') -> length (q_glob Q') = length (a_qglob s') ->
  Permutation (qentries (a_qloc s') (q_loc Q') ++ qentries (a_qglob s') (q_glob Q'))
              ((CPrim c n, k) :: qentries (a_qloc s) (q_loc Q) ++ qentries (a_qglob s) (q_glob Q)) ->
  Permutation (map qb_slot (q_loc Q' ++ q_glob Q')) (map xb_slot newb ++ map qb_slot (q_loc Q ++ q_glob Q)) ->
  (forall y, In y (x_busy X') /\ xb_st y = BQuar <-> (In y (x_busy X) /\ xb_st y = BQuar) \/ y = mkXBusy c k n BQuar b1 ctx) ->
  (forall y, In y (x_busy X') /\ xb_st y = BBatch <-> (In y (x_busy X) /\ xb_st y = BBatch) \/ In y newb) ->
  Forall (fun y => xb_st y = BBatch /\ xb_class y = K_BATCH_CLASS /\ 0 <= xb_slot y) newb ->
  (forall y, In y (x_busy X) -> xb_st y = BQuar -> xb_class y = c -> xb_slot y = k -> False) ->
  (forall y, In y (x_busy X) -> xb_st y = BBatch -> xb_class y = K_BATCH_CLASS -> In (xb_slot y) (map xb_slot newb) -> False) ->
  List.NoDup (map xb_slot newb) -> 0 <= k ->
  q_pend Q' = q_pend Q ->
  qcoupled L s' X' Q'.
Proof using . ltac2:(PinC.pin_clear [@L; @X; @Q; @c; @k; @n; @b1; @ctx; @ch]).
  intros L s s' X X' Q Q' c k n b1 ctx newb (LN1 & LN2 & OK & ND1 & ND2 & BS & PS & NN) L1 L2 PE PB HQ HB NEWB FQ FB NDB K0 PD.
  unfold qcoupled. cbv zeta. rewrite PD.
  split; [exact L1|]. split; [exact L2|]. split.
  { eapply Permutation_Forall; [apply Permutation_sym; exact PE|]. constructor.
    - unfold qentry_ok. cbn [fst snd]. exists b1, ctx. apply (proj1 (proj2 (HQ _) (or_intror eq_refl))).
    - eapply Forall_impl; [| exact OK]. intros [ch k'] HOK. unfold qentry_ok in *. cbn [fst snd] in *.
      destruct ch as [c' n'| mb ms n']; [| exact I]. destruct HOK as (b1' & ctx' & Hin). exists b1', ctx'.
      apply (proj1 (proj2 (HQ _) (or_introl (conj Hin eq_refl)))). }
  split.
  { eapply Permutation_NoDup'; [apply Permutation_app_tail; apply qprim_ids_perm; apply Permutation_sym; exact PE|]. cbn [qprim_ids flat_map fst snd app].
    constructor; [| exact ND1]. intros Hin. apply (PS c k) in Hin. destruct Hin as (y & Hy & Sy & Cy & Ky). exact (FQ y Hy Sy Cy Ky). }
  split.
  { eapply Permutation_NoDup'; [apply Permutation_sym; exact PB|]. apply List.NoDup_app; [exact NDB| exact ND2|].
    intros k0 Hn Ho. apply (BS k0) in Ho. destruct Ho as (y & Hy & Sy & Cy & Ky). subst k0. exact (FB y Hy Sy Cy Hn). }
  split.
  { intros k0. split.
    - intros H. apply (Permutation_in _ PB) in H. apply in_app_iff in H. destruct H as [H|H].
      + apply in_map_iff in H. destruct H as (y & <- & Hy). pose proof (proj1 (Forall_forall _ _) NEWB y Hy) as (Sy & Cy & _).
        exists y. split; [apply (proj1 (proj2 (HB y) (or_intror Hy)))|]. auto.
      + apply (BS k0) in H. destruct H as (y & Hy & Sy & Cy & Ky). exists y. split; [apply (proj1 (proj2 (HB y) (or_introl (conj Hy Sy))))|]. auto.
    - intros (y & Hy & Sy & Cy & Ky). eapply Permutation_in; [apply Permutation_sym; exact PB|]. apply in_app_iff.
      destruct (proj1 (HB y) (conj Hy Sy)) as [[Hy0 _]|Hn].
      + right. apply (BS k0). exists y. auto.
      + left. subst k0. apply in_map. exact Hn. }
  split.
  { intros c0 k0. split.
    - intros H. apply (Permutation_in _ (Permutation_app_tail (q_pend Q) (qprim_ids_perm _ _ PE))) in H. cbn [qprim_ids flat_map fst snd app] in H. destruct H as [E|H].
      + injection E as <- <-. exists (mkXBusy c k n BQuar b1 ctx). split; [apply (proj1 (proj2 (HQ _) (or_intror eq_refl)))|]. cbn. auto.
      + apply (PS c0 k0) in H. destruct H as (y & Hy & Sy & Cy & Ky). exists y. split; [apply (proj1 (proj2 (HQ y) (or_introl (conj Hy Sy))))|]. auto.
    - intros (y & Hy & Sy & Cy & Ky). eapply Permutation_in; [apply Permutation_app_tail; apply qprim_ids_perm; apply Permutation_sym; exact PE|].
      cbn [qprim_ids flat_map fst snd app].
      destruct (proj1 (HQ y) (conj Hy Sy)) as [[Hy0 _]| ->].
      + right. apply (PS c0 k0). exists y. auto.
      + left. cbn in Cy, Ky. subst. reflexivity. }
  eapply Permutation_Forall; [apply Permutation_sym; exact PB|]. apply Forall_app. split; [| exact NN].
  apply Forall_forall. intros k0 H. apply in_map_iff in H. destruct H as (y & <- & Hy).
  pose proof (proj1 (Forall_forall _ _) NEWB y Hy) as (_ & _ & P). exact P.
Qed.
Section Batch.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (k24 cnt : Z).
Definition bbatch : xbusy := mkXBusy K_BATCH_CLASS k24 0 BBatch 0 0.
Definition xbatch : aconc :=
  mkAConc (fun c' => if c' =? K_BATCH_CLASS then mkXClass (xc_free (x_cls X K_BATCH_CLASS)) (removelast (xc_cache (x_cls X K_BATCH_CLASS))) else x_cls X c')
          (bbatch :: x_busy X).
Hypothesis WF : awf L st X.
Hypothesis CNT : c_count (get_cls st K_BATCH_CLASS) = cnt.
Hypothesis POS : 0 < cnt.
Hypothesis NK : nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (cnt - 1)) = Some k24.
Lemma cache24_split : xc_cache (x_cls X K_BATCH_CLASS) = removelast (xc_cache (x_cls X K_BATCH_CLASS)) ++ [k24]
  /\ Z.of_nat (length (removelast (xc_cache (x_cls X K_BATCH_CLASS)))) = cnt - 1.
Proof using rc L st X k24 cnt WF CNT POS NK. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @k24; @cnt; @WF; @CNT; @POS;
  @NK]).
  destruct WF as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & LENC & _).
  rewrite CNT in LENC.
  assert (C : xc_cache (x_cls X K_BATCH_CLASS) = removelast (xc_cache (x_cls X K_BATCH_CLASS)) ++ [k24]).
  { apply cache_split_last. rewrite <- NK. f_equal. lia. }
  split; [exact C|]. rewrite length_removelast; [lia|]. intros E. rewrite E in LENC. cbn in LENC. lia.
Qed.
Lemma k24_not_busy : ~ In k24 (busy_slots X K_BATCH_CLASS) /\ 0 <= k24 < ndist st K_BATCH_CLASS
  /\ ~ In k24 (xc_free (x_cls X K_BATCH_CLASS)) /\ ~ In k24 (removelast (xc_cache (x_cls X K_BATCH_CLASS))).
Proof using rc L st X k24 cnt WF CNT POS NK. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @k24; @cnt; @WF; @CNT; @POS;
  @NK]).
  destruct WF as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & LENC & _ & ND & RANGE).
  destruct cache24_split as [C _]. rewrite C in ND, RANGE.
  assert (IN : In k24 (xc_free (x_cls X K_BATCH_CLASS) ++ (removelast (xc_cache (x_cls X K_BATCH_CLASS)) ++ [k24]) ++ busy_slots X K_BATCH_CLASS)).
  { apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
  split; [| split; [exact (RANGE k24 IN)| ]].
  - intros Hb. rewrite app_assoc in ND. eapply (NoDup_app_disjoint _ _ k24 ND); [| exact Hb].
    apply in_or_app. right. apply in_or_app. right. left. reflexivity.
  - rewrite <- !app_assoc in ND. cbn [app] in ND.
    replace (xc_free (x_cls X K_BATCH_CLASS) ++ removelast (xc_cache (x_cls X K_BATCH_CLASS)) ++ k24 :: busy_slots X K_BATCH_CLASS)
      with ((xc_free (x_cls X K_BATCH_CLASS) ++ removelast (xc_cache (x_cls X K_BATCH_CLASS))) ++ k24 :: busy_slots X K_BATCH_CLASS) in ND
      by (rewrite <- app_assoc; reflexivity).
    destruct (NoDup_mid _ _ k24 ND) as [NI _].
    split; intros H; apply NI; apply in_or_app; left; apply in_or_app; [left| right]; exact H.
Qed.
Lemma busy_slots_xbatch : forall c', busy_slots xbatch c' = (if K_BATCH_CLASS =? c' then [k24] else []) ++ busy_slots X c'.
Proof using rc L st X k24 cnt WF NK. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @k24; @cnt; @WF; @NK]). intros. unfold
  xbatch. rewrite busy_slots_cons. cbn [xb_class xb_slot bbatch]. destruct X. reflexivity. Qed.
Lemma In_xbatch : forall y, In y (x_busy xbatch) <-> y = bbatch \/ In y (x_busy X).
Proof using X k24. ltac2:(PinC.pin_clear [@X; @k24]). intros y. unfold xbatch. cbn [x_busy In]. split; intros [H|H];
  auto. Qed.
End Batch.
End AFreeRep.

Module AFreeRep_2.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl BothRuntimeState_general2And3More.ABase_general.ABase
    C8_Iface_general.ABase
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ
  BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP C8_Iface_general.AHeapP
    AFreeModelAnd4More.AFreeModel ARepQP RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import ATypes AFreeRep.
Lemma qnum_free : forall st p ch,
  qnum st -> 0 <= chunk_size ch ->
  let st1 := set_live (delete p (a_live st)) st in
  let st2 := st_enq st1 ch in
  (Q_CACHE < a_qloc_bytes st2 -> a_qglob_bytes st2 + a_qloc_bytes st2 <= Q_MAX) ->
  qnum (st_after st2)
  /\ a_qloc_bytes st2 = batches_bytes (a_qloc st2) /\ a_qglob_bytes st2 = a_qglob_bytes st /\ a_qglob st2 = a_qglob st
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st2 ++ a_qglob st2).
Proof using . ltac2:(PinC.pin_clear [@st; @p; @ch]).
  intros st p ch (N1 & N2 & N3 & N4 & N5) NN st1 st2 NOREC.
  assert (S2 : a_qloc_bytes st2 = batches_bytes (a_qloc st2) /\ a_qglob_bytes st2 = a_qglob_bytes st /\ a_qglob st2 = a_qglob st
               /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st2 ++ a_qglob st2)).
  { subst st2. unfold st_enq. destruct (enq_app st1 ch) as [s|] eqn:E.
    - destruct (enq_app_Some st1 ch s E) as (l & bl & QL & NF & ->). cbn -[batches_bytes Z.add].
      subst st1. cbn -[batches_bytes Z.add] in QL |- *. rewrite QL in N1, N3.
      rewrite batches_bytes_app, batches_bytes_cons, batches_bytes_nil in N1 |- *. cbn [b_size].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
      rewrite <- app_assoc in N3 |- *. apply Forall_app in N3. destruct N3 as [F1 F2]. inversion F2; subst.
      apply Forall_app. split; [exact F1|]. constructor; [cbn; lia| assumption].
    - pose proof (enq_new_core ch st1) as (_ & G1 & G2 & _ & L1 & L2 & _). rewrite G1, G2, L1, L2. subst st1. cbn -[batches_bytes Z.add].
      rewrite batches_bytes_app, batches_bytes_cons, batches_bytes_nil. cbn [b_size].
      split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
      rewrite <- app_assoc. apply Forall_app in N3. destruct N3 as [F1 F2].
      apply Forall_app. split; [exact F1|]. constructor; [cbn; unfold Q_BATCH_BYTES; lia| exact F2]. }
  split; [| exact S2]. destruct S2 as (B1 & B2 & B3 & B4).
  unfold st_after, qnum. destruct (Z.ltb_spec Q_CACHE (a_qloc_bytes st2)) as [LT|GE]; cbn -[batches_bytes Z.add].
  - specialize (NOREC LT). rewrite B2, B3 in *. rewrite ?batches_bytes_app, ?batches_bytes_nil, ?app_nil_r, ?Z.add_0_r.
    split; [reflexivity|]. split; [lia|]. split; [| unfold Q_CACHE; lia].
    apply Forall_app in B4. destruct B4 as [F1 F2]. apply Forall_app. split; [exact F2| exact F1].
  - rewrite B2, B3 in *. repeat split; try assumption; lia.
Qed.
Lemma lb_remove_cons_same : forall p A n LB, lb_remove p (HB p A n :: LB) = lb_remove p LB.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold lb_remove. cbn. rewrite N.eqb_refl. cbn. reflexivity. Qed.
Lemma lb_remove_cons_other : forall p q A n LB, q <> p -> lb_remove p (HB q A n :: LB) = HB q A n :: lb_remove p LB.
Proof using . ltac2:(PinC.pin_clear [@p]). intros. unfold lb_remove. cbn. destruct (N.eqb_spec q p); [congruence|]. cbn.
  reflexivity. Qed.
Lemma lb_remove_cons_fake : forall p cls A n LB, lb_remove p (mkABlock (ABFake cls) A n :: LB) = mkABlock (ABFake cls) A n :: lb_remove p LB.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold lb_remove. cbn. reflexivity. Qed.
Lemma hb_ids_lb_remove : forall p LB, hb_ids (lb_remove p LB) = List.filter (fun q => negb (N.eqb q p)) (hb_ids LB).
Proof using . ltac2:(PinC.pin_clear [@p; @n]).
  intros p LB. induction LB as [|[[q|cls] A n] LB IH].
  - reflexivity.
  - destruct (N.eq_dec q p) as [->|NE].
    + rewrite lb_remove_cons_same. cbn [hb_ids flat_map ab_kind app List.filter]. rewrite N.eqb_refl. cbn [negb]. exact IH.
    + rewrite lb_remove_cons_other by exact NE. cbn [hb_ids flat_map ab_kind app List.filter].
      destruct (N.eqb_spec q p) as [E|_]; [congruence|]. cbn [negb]. unfold hb_ids in IH. rewrite IH. reflexivity.
  - rewrite lb_remove_cons_fake. cbn [hb_ids flat_map ab_kind app]. exact IH.
Qed.
Lemma In_lb_remove : forall p LB blk, In blk (lb_remove p LB) <-> In blk LB /\ ab_kind blk <> ABHeap p.
Proof using . ltac2:(PinC.pin_clear [@p; @n; @NK]).
  intros p LB blk. induction LB as [|[[q|cls] A n] LB IH].
  - cbn. tauto.
  - destruct (N.eq_dec q p) as [->|NE].
    + rewrite lb_remove_cons_same. rewrite IH. cbn [In]. split; [tauto|]. intros [[<-|H] NK]; [cbn in NK; congruence| tauto].
    + rewrite lb_remove_cons_other by exact NE. cbn [In]. rewrite IH. split; [| tauto].
      intros [<-|H]; [| tauto]. split; [left; reflexivity|]. cbn. congruence.
  - rewrite lb_remove_cons_fake. cbn [In]. rewrite IH. split; [| tauto].
    intros [<-|H]; [| tauto]. split; [left; reflexivity|]. cbn. congruence.
Qed.
Lemma NoDup_lb_remove : forall p LB, List.NoDup LB -> List.NoDup (lb_remove p LB).
Proof using . ltac2:(PinC.pin_clear [@p; @n]).
  intros p LB ND. induction LB as [|[[q|cls] A n] LB IH]; [constructor| |].
  - inversion ND; subst. destruct (N.eq_dec q p) as [->|NE].
    + rewrite lb_remove_cons_same. apply IH. assumption.
    + rewrite lb_remove_cons_other by exact NE. constructor; [| apply IH; assumption].
      intros Hin. apply In_lb_remove in Hin. tauto.
  - inversion ND; subst. rewrite lb_remove_cons_fake. constructor; [| apply IH; assumption].
    intros Hin. apply In_lb_remove in Hin. tauto.
Qed.
Lemma sec_same_free : forall st p c n s,
  (a_live st) !! p = Some (CPrim c n) -> same_core (set_live (delete p (a_live st)) st) s ->
  Permutation (qfilt is_sec s) (qfilt is_sec st) ->
  sec_same st s.
Proof using . ltac2:(PinC.pin_clear [@st; @p; @c; @n]).
  intros st p c n s LIVE (E1 & E2 & E3 & E4 & E5 & E6 & E7 & _) PQ. unfold sec_same. cbn in *.
  rewrite E7, E6, E5, E1. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - intros p' mb ms n'. destruct (N.eq_dec p' p) as [->|NE].
    + rewrite lookup_delete_eq, LIVE. split; [discriminate| congruence].
    + rewrite lookup_delete_ne by congruence. tauto.
  - eapply sec_chunks_of_delete_prim; [exact LIVE| exact E1| exact PQ].
Qed.
Lemma sec_chunks_qperm : forall st s,
  a_live s = a_live st -> Permutation (qfilt is_sec s) (qfilt is_sec st) -> Permutation (sec_chunks_of s) (sec_chunks_of st).
Proof using . ltac2:(PinC.pin_clear [@st]). intros st s EL PQ. unfold sec_chunks_of, achunks. rewrite EL,
  !filter_is_sec_app. apply Permutation_app_head. exact PQ. Qed.
Lemma sec_chunks_free : forall st p c n s,
  (a_live st) !! p = Some (CPrim c n) -> a_live s = delete p (a_live st) ->
  Permutation (qfilt is_sec s) (qfilt is_sec st) ->
  Permutation (sec_chunks_of s) (sec_chunks_of st).
Proof using . ltac2:(PinC.pin_clear [@st; @p; @c; @n]). intros st p c n s LIVE EL PQ. eapply sec_chunks_of_delete_prim;
  [exact LIVE| exact EL| exact PQ]. Qed.
Section QUpdates.
Context {rc : runConstT}.
Local Abbreviation quar_class := (AFreeRep.quar_class (rc:=rc)).
Local Abbreviation key_fresh := (AFreeRep.key_fresh (rc:=rc)).
Local Abbreviation awf_xquar := (AFreeRep.awf_xquar (rc:=rc)).
Local Abbreviation k24_not_busy := (AFreeRep.k24_not_busy (rc:=rc)).
Variables (L : alayout) (st : astate) (X : aconc) (Q : qconc) (p : aptr) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
Let ch := CPrim c n.
Let X1 := xquar X c k n b1 ctx l1 l2.
Hypothesis XB : x_busy X = l1 ++ bfreed p c k n b1 ctx :: l2.
Hypothesis WF : awf L st X.
Hypothesis CP : qcoupled L st X Q.
Lemma HQ_xquar : forall y, In y (x_busy X1) /\ xb_st y = BQuar <-> (In y (x_busy X) /\ xb_st y = BQuar) \/ y = mkXBusy c k n BQuar b1 ctx.
Proof using X p c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@X; @p; @c; @k; @n; @b1; @ctx; @l1; @l2; @XB; @X1]).
  intros y. subst X1. rewrite (In_xquar X c k n b1 ctx l1 l2 y), (In_X X p c k n b1 ctx l1 l2 XB y). unfold bquar, bfreed.
  split.
  - intros [[H| ->] S]; [left; auto| right; reflexivity].
  - intros [[[H| ->] S]| ->]; [split; [left; exact H| exact S]| cbn in S; discriminate| split; [right; reflexivity| reflexivity]].
Qed.
Lemma HB_xquar : forall y, In y (x_busy X1) /\ xb_st y = BBatch <-> (In y (x_busy X) /\ xb_st y = BBatch) \/ In y [].
Proof using X p c k n b1 ctx l1 l2 XB. ltac2:(PinC.pin_clear [@X; @p; @c; @k; @n; @b1; @ctx; @l1; @l2; @XB; @X1]).
  intros y. subst X1. rewrite (In_xquar X c k n b1 ctx l1 l2 y), (In_X X p c k n b1 ctx l1 l2 XB y). unfold bquar, bfreed.
  split.
  - intros [[H| ->] S]; [left; auto| cbn in S; discriminate].
  - intros [[[H| ->] S]|[]]; [split; [left; exact H| exact S]| cbn in S; discriminate].
Qed.
Lemma FQ_X : forall y, In y (x_busy X) -> xb_st y = BQuar -> xb_class y = c -> xb_slot y = k -> False.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  intros y Hy Sy Cy Ky. apply (In_X X p c k n b1 ctx l1 l2 XB) in Hy. destruct Hy as [Hy| ->]; [| cbn in Sy; discriminate].
  exact (key_fresh L st X p c k n b1 ctx l1 l2 XB WF y Hy Cy Ky).
Qed.
Lemma k_nonneg : 0 <= k.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  destruct WF as (_ & _ & _ & _ & _ & PERC & _).
  destruct (PERC c (quar_class L st X p c k n b1 ctx l1 l2 XB WF)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RANGE).
  enough (In k (busy_slots X c)) by (specialize (RANGE k ltac:(apply in_or_app; right; apply in_or_app; right; assumption)); lia).
  rewrite (busy_slots_split X p c k n b1 ctx l1 l2 XB), Z.eqb_refl. apply in_or_app. right. left. reflexivity.
Qed.
Lemma qcoupled_app : forall s' l bl ql qz ia,
  a_qloc st = l ++ [bl] -> q_loc Q = ql ++ [qz] ->
  a_qloc s' = l ++ [mkABatch (b_count bl + 1) (b_size bl + n) (ch :: b_chunks bl)] -> a_qglob s' = a_qglob st ->
  qcoupled L s' X1 (mkQConc (ql ++ [mkQB (qb_slot qz) (k :: qb_ks qz)]) (q_glob Q) ia (q_pend Q)).
Proof using rc L st X Q p c k n b1 ctx l1 l2 XB WF CP. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @Q; @p; @c; @k; @n; @b1;
  @ctx; @l1; @l2; @XB; @WF; @CP; @X1]).
  intros s' l bl ql qz ia QL QQ QL' QG'.
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & _).
  assert (LNl : length ql = length l).
  { rewrite QL, QQ, !length_app in LN1. cbn in LN1. lia. }
  eapply (qcoupled_add1 L st s' X X1 Q _ c k n b1 ctx []); try exact CP.
  - cbn [q_loc]. rewrite QL', !length_app. cbn. lia.
  - cbn [q_glob]. rewrite QG'. exact LN2.
  - cbn [q_loc q_glob]. rewrite QL', QG', QL, QQ. rewrite !qentries_app by exact LNl. cbn [qentries combine b_chunks qb_ks app].
    rewrite <- !app_assoc. cbn [app]. apply Permutation_sym. rewrite ?app_nil_r.
    apply Permutation_middle.
  - cbn [q_loc q_glob map app]. rewrite QQ, !map_app. cbn [map qb_slot]. apply Permutation_refl.
  - exact HQ_xquar.
  - exact HB_xquar.
  - constructor.
  - exact FQ_X.
  - intros y _ _ _ [].
  - constructor.
  - exact k_nonneg.
  - reflexivity.
Qed.
Lemma qcoupled_new : forall s' k24 cnt sz ia,
  c_count (get_cls st K_BATCH_CLASS) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (cnt - 1)) = Some k24 ->
  a_qloc s' = a_qloc st ++ [mkABatch 1 sz [ch]] -> a_qglob s' = a_qglob st ->
  qcoupled L s' (xbatch X1 k24) (mkQConc (q_loc Q ++ [mkQB k24 [k]]) (q_glob Q) ia (q_pend Q)).
Proof using rc L st X Q p c k n b1 ctx l1 l2 XB WF CP. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @Q; @p; @c; @k; @n; @b1;
  @ctx; @l1; @l2; @XB; @WF; @CP; @k24; @cnt; @CNT; @POS; @NK; @X1]).
  intros s' k24 cnt sz ia CNT POS NK QL' QG'.
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & _ & BS & _).
  assert (WF1 : awf L (set_live (delete p (a_live st)) st) X1).
  { subst X1. apply (awf_xquar L st X p c k n b1 ctx l1 l2 XB WF); reflexivity. }
  pose proof (k24_not_busy L _ X1 k24 cnt WF1 CNT POS NK) as (NB & KR & _).
  eapply (qcoupled_add1 L st s' X (xbatch X1 k24) Q _ c k n b1 ctx [bbatch k24]); try exact CP.
  - cbn [q_loc]. rewrite QL', !length_app. cbn. lia.
  - cbn [q_glob]. rewrite QG'. exact LN2.
  - cbn [q_loc q_glob]. rewrite QL', QG'. rewrite !qentries_app by exact LN1. cbn [qentries combine b_chunks qb_ks app].
    apply Permutation_sym. rewrite <- ?app_assoc. cbn [app]. apply Permutation_middle.
  - cbn [q_loc q_glob map xb_slot bbatch]. rewrite <- app_assoc, !map_app. cbn [map qb_slot app]. apply Permutation_sym.
    apply Permutation_middle.
  - intros y. rewrite (In_xbatch X1 k24 y). rewrite <- (HQ_xquar y). unfold bbatch. split.
    + intros [[-> |H] S]; [cbn in S; discriminate| exact (conj H S)].
    + intros [H S]. split; [right; exact H| exact S].
  - intros y. rewrite (In_xbatch X1 k24 y). cbn [In]. split.
    + intros [[-> |H] S]; [right; left; reflexivity|]. left. destruct (proj1 (HB_xquar y) (conj H S)) as [HS|[]]. exact HS.
    + intros [[H S]|[<-|[]]].
      * split; [right| exact S]. exact (proj1 (proj2 (HB_xquar y) (or_introl (conj H S)))).
      * split; [left; reflexivity| reflexivity].
  - constructor; [| constructor]. cbn. split; [reflexivity|]. split; [reflexivity| lia].
  - exact FQ_X.
  - intros y Hy Sy Cy Hin. cbn in Hin. destruct Hin as [E|[]]. apply NB. subst X1. rewrite (busy_slots_xquar X p c k n b1 ctx l1 l2 XB).
    unfold busy_slots. rewrite E. apply in_map. apply List.filter_In. split; [exact Hy| rewrite Cy; apply Z.eqb_refl].
  - constructor; [intros []| constructor].
  - exact k_nonneg.
  - reflexivity.
Qed.
Lemma qcoupled_drain : forall s s' X' Q' ia,
  qcoupled L s X' Q' ->
  a_qloc s' = [] -> a_qglob s' = a_qglob s ++ a_qloc s ->
  qcoupled L s' X' (mkQConc [] (q_glob Q' ++ q_loc Q') ia (q_pend Q')).
Proof using L. ltac2:(PinC.pin_clear [@L]).
  intros s s' X' Q' ia CP' QL' QG'. pose proof CP' as CP0. destruct CP0 as (LN1 & LN2 & _).
  eapply qcoupled_perm; [exact CP'| cbn; rewrite QL'; reflexivity| cbn; rewrite QG', !length_app; lia| | | reflexivity].
  - cbn [q_loc q_glob]. rewrite QL', QG'. cbn [qentries app]. rewrite qentries_app by exact LN2. apply Permutation_app_comm.
  - cbn [q_loc q_glob]. cbn [app]. rewrite !map_app. apply Permutation_app_comm.
Qed.
End QUpdates.
End AFreeRep_2.

Module ARefill_iface.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu AsanCtrl.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Definition cache_refill_tree {R} (st : astate) (c : Z) (k : astate -> bool -> AM R) : AM R :=
  let st1 := init_cache st in
  let n := max_count st1 c / 2 in
  let r1 := get_cls st1 c in
  let take (st2 : astate) : AM R :=
    let r2 := get_cls st2 c in
    if c_num_freed r2 <? n then aundef_ (UCheck 229) (k st2 false)
    else k (put_cls c (cls_set_count (n - 1) (cls_set_num_freed (c_num_freed r2 - n) r2)) st2) true in
  if n <=? c_num_freed r1 then take st1
  else populate_free_array st1 c (n - c_num_freed r1) (fun st2 ok => if ok then take st2 else k st2 false).
Lemma cache_alloc_unfold : forall {R} st c (k : astate -> bool -> AM R),
  cache_alloc st c k =
    (if 0 <? c_count (get_cls st c) then k (put_cls c (cls_set_count (c_count (get_cls st c) - 1) (get_cls st c)) st) true
     else cache_refill_tree st c k).
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.
Definition apop (c : Z) (st : astate) : astate :=
  put_cls c (cls_set_count (c_count (get_cls st c) - 1) (get_cls st c)) st.
Lemma put_cls_put_cls : forall c r1 r2 st, put_cls c r2 (put_cls c r1 st) = put_cls c r2 st.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold put_cls, set_cls. cbn. f_equal. apply insert_insert_eq. Qed.
Lemma get_cls_put_cls : forall c r st, get_cls (put_cls c r st) c = r.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold get_cls, put_cls, set_cls. cbn. rewrite lookup_insert_eq.
  reflexivity. Qed.
Lemma take_is_apop : forall c n st2,
  put_cls c (cls_set_count (n - 1) (cls_set_num_freed (c_num_freed (get_cls st2 c) - n) (get_cls st2 c))) st2
  = apop c (put_cls c (cls_set_count n (cls_set_num_freed (c_num_freed (get_cls st2 c) - n) (get_cls st2 c))) st2).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold apop. rewrite get_cls_put_cls, put_cls_put_cls. reflexivity.
  Qed.
End ARefill_iface.

Module AFreeGeo.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl
    AFreeModelAnd4More.AModelFacts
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
Lemma rz_log_range : forall n, 0 <= rz_log n <= 7.
Proof using . ltac2:(PinC.pin_clear [@n]). intros n. unfold rz_log. repeat (destruct (_ <=? _)); lia. Qed.
Lemma rz_size_facts : forall n, 0 <= n -> 16 <= rz_size n <= 2048 /\ rz_size n mod 16 = 0.
Proof using . ltac2:(PinC.pin_clear [@n]).
  intros n Hn. rewrite rz_size_eq. pose proof (rz_log_range n) as R.
  assert (E : exists i, (i <= 7)%nat /\ rz_log n = Z.of_nat i) by (exists (Z.to_nat (rz_log n)); split; lia).
  destruct E as (i & Hi & ->). do 8 (destruct i as [|i]; [cbn; lia|]). lia.
Qed.
Lemma rounded_size_facts : forall n, 0 <= n -> n <= rounded_size n /\ 8 <= rounded_size n /\ rounded_size n mod 8 = 0 /\ rup n 8 <= rounded_size n
  /\ rounded_size n <= n + 15.
Proof using . ltac2:(PinC.pin_clear [@n]).
  intros n Hn. unfold rounded_size, rup. Z.div_mod_to_equations. nia.
Qed.
End AFreeGeo.

Module AKitQ.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineSteps_MStateAndPropExec.MState asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma le4_two_bytes : forall b0 b1 : Z, 0 <= b0 < 256 -> 0 <= b1 < 256 ->
  le4 (Z_to_bv 64 (b0 + 256 * b1)) = [Z_to_bv 8 b0; Z_to_bv 8 b1; Z_to_bv 8 0; Z_to_bv 8 0].
Proof using . ltac2:(PinC.pin_clear []).
  intros b0 b1 H0 H1. unfold le4. rewrite unsigned_lit by lia. cbn [Z_to_le_bytes].
  rewrite !Z.shiftr_shiftr by lia. change (8+8) with 16. change (16+8) with 24. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^8) with 256. change (2^16) with 65536. change (2^24) with 16777216.
  f_equal; [apply Z_to_bv8_mod; change (2^8) with 256; Z.div_mod_to_equations; nia|].
  f_equal; [apply Z_to_bv8_mod; change (2^8) with 256; Z.div_mod_to_equations; nia|].
  f_equal; [apply Z_to_bv8_mod; change (2^8) with 256; Z.div_mod_to_equations; nia|].
  f_equal. apply Z_to_bv8_mod; change (2^8) with 256; Z.div_mod_to_equations; nia.
Qed.
Lemma byte0_of_word : forall s0 hi, 0 <= s0 < 256 -> 0 <= hi -> Z.land (s0 + 256 * hi) 255 = s0.
Proof using . ltac2:(PinC.pin_clear []).
  intros s0 hi H0 Hh. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2^8) with 256.
  Z.div_mod_to_equations. lia.
Qed.
Lemma byte0_cas_val : forall x s1, 0 <= x -> 0 <= s1 < 256 ->
  Z.lxor x (Z.land (Z.lxor x s1) 255) = x - x mod 256 + s1.
Proof using . ltac2:(PinC.pin_clear []).
  intros x s1 Hx Hs. set (r := x - x mod 256 + s1).
  assert (Hr : 0 <= r) by (subst r; Z.div_mod_to_equations; lia).
  assert (Rlo : r mod 2^8 = s1) by (subst r; change (2^8) with 256; Z.div_mod_to_equations; lia).
  assert (Rhi : r / 2^8 = x / 2^8) by (subst r; change (2^8) with 256; Z.div_mod_to_equations; lia).
  apply Z.bits_inj'. intros k Hk.
  rewrite Z.lxor_spec, Z.land_spec, Z.lxor_spec. change 255 with (Z.ones 8).
  destruct (Z_lt_le_dec k 8) as [Hlt|Hge].
  - rewrite Z.ones_spec_low by lia. rewrite <- (Z.mod_pow2_bits_low r 8 k) by lia. rewrite Rlo.
    destruct (Z.testbit x k), (Z.testbit s1 k); reflexivity.
  - rewrite Z.ones_spec_high by lia.
    replace k with ((k - 8) + 8) at 4 by lia. rewrite <- (Z.div_pow2_bits r 8 (k - 8)) by lia. rewrite Rhi.
    rewrite Z.div_pow2_bits by lia. replace (k - 8 + 8) with k by lia.
    destruct (Z.testbit x k), (Z.testbit s1 k); reflexivity.
Qed.
Lemma byte0_cas : forall s0 s1 hi, 0 <= s0 < 256 -> 0 <= s1 < 256 -> 0 <= hi ->
  Z.lxor (s0 + 256 * hi) (Z.land (Z.lxor (s0 + 256 * hi) s1) 255) = s1 + 256 * hi.
Proof using . ltac2:(PinC.pin_clear []). intros. rewrite byte0_cas_val by lia. Z.div_mod_to_equations. lia. Qed.
End AKitQ.

Module AFrameD.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude
  asan_agrees_alloc_forced_only.Lib.LiaTuning MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step RegsEquivAnd2More.Frame STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section WithSegs.
Variable segs : list Segment.
Lemma wview_agree : forall m m' (x : word), m' x = m x -> wview segs m' x = wview segs m x.
Proof using segs. ltac2:(PinC.pin_clear [@segs]). intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.
Lemma wr_at_agree : forall m m' A n,
  wr_at segs m A n -> (forall i, 0 <= i < n -> m' (wa (A + i)) = m (wa (A + i))) -> wr_at segs m' A n.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros m m' A n (H0 & H1 & H) E. split; [exact H0|]. split; [exact H1|].
  intros i Hi. rewrite (wview_agree m m' _ (E i Hi)). apply H. exact Hi.
Qed.
Lemma wr_at_transportD : forall W m m' A n,
  wr_at segs m A n -> munch W m m' -> disjoint_from W A n -> wr_at segs m' A n.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros W m m' A n WR MU D. pose proof WR as (H0 & H1 & _).
  eapply wr_at_agree; [exact WR|]. intros i Hi. apply MU.
  rewrite wa_unsigned by lia. eapply disjoint_outside; [exact D | lia].
Qed.
Lemma rw_cells_transportD : forall W m m' A cs,
  rw_cells segs m A cs -> munch W m m' ->
  disjoint_from W A (Z.of_nat (cells_size cs)) ->
  rw_cells segs m' A cs.
Proof using segs. ltac2:(PinC.pin_clear [@segs]).
  intros W m m' A cs [[Hwf Hb] Hw] MU D. split; [split; [exact Hwf|]|].
  - eapply bytes_at_transport; eauto. rewrite cells_bytes_length by assumption. exact D.
  - eapply wr_at_transportD; eauto.
Qed.
End WithSegs.
End AFrameD.

Module AFreeStoreK.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast
    BothRuntimeState_general2And3More.ABase_general.ABase
  KitCore_general.ABase STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Lemma sclr_int : forall a n, BothRuntimeState_general2And3More.ABase_general.ABase.sclr a n -> 0 <= a -> a + n <=
  18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold BothRuntimeState_general2And3More.ABase_general.ABase.sclr, KLS in H. destruct H;
  [exists 0 | exists 1]; lia. Qed.
Ltac kshare T G := match T with context [?x] => is_var x; lazymatch G with context [x] => idtac end end.
Ltac kprune := lazymatch goal with |- ?G =>
  repeat match goal with H : ?P \/ ?Q |- _ => tryif kshare (P \/ Q) G then fail else clear H end end.
Ltac klia := first [ assumption | solve [kprune; lia] | lia ].
End AFreeStoreK.

Module F_adepot1.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.Tac AFreeModelAnd4More.ShadowTac
    STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Ltac shr0 :=
  repeat match goal with |- context [Z.shiftr ?x ?k] =>
    replace (Z.shiftr x k) with 0%Z by (rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia) end.
Ltac solve_load_of_F_adepot1 := first [ solve_load_guarded | solve_load_image ].
End F_adepot1.
