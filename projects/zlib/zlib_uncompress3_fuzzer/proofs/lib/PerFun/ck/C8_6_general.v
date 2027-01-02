(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: AFreeStore.v (release lines
   20-25, 28-41, 43-74, 76-84, 86-87, 89-102, 104-114, 116-133, 135-142, 144, 146-161, 163-176, 178-182, 184-185,
   187-193, 205-1200, 1202; addresses written as Symbols names), AFreeMid.v (release lines 20-23, 25-33, 51-64, 68-76,
   84-117, 120-151, 153-184, 196-552; addresses written as Symbols names), AFreeStoreR.v (release lines 20-25, 28-41,
   43-49, 51-55, 57-61, 63-67, 69-98, 110-138, 141-189, 201-1028; addresses written as Symbols names), F_amalloc_pre.v
   (release lines 25-46, 48-218), F_amalloc_preS.v (release lines 25-46, 48-218), F_amalloc_tailg.v (release lines
   18-26, 74-76, 90-94, 96-113, 115-295; addresses written as Symbols names), ARepStoreG.v (release lines 19-22, 25-41,
   44-53, 60-62, 64-66, 68-70, 72-75, 77-82, 84-89, 91-97, 99-103, 106-134, 136-145, 147-153, 158-177, 186-628),
   ARepInit_kit.v (release lines 16-38, 41-64, 85-89, 91-95, 97-105, 107-112, 114-119, 121-124, 126-135, 137-148,
   150-160, 162-163, 165-172, 174-186, 189, 191, 193-194, 196-207, 209-224, 226-236, 259-265, 267-268, 270-271, 273-282,
   284-290, 292-298, 300-306, 321-336, 344-353); in the 8 modules made from release files, these sentences that the
   release texts do not have: 30 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in all 8 modules); 41 Local redefinitions that set the
   tactic hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release
   bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 8 other Local redefinitions, of
   transport_chunks, each with the body that a release file gives that tactic, but with names in each body written with
   a longer module path in front (for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 97
   lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section variables
   that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all stay; in
   those modules, besides the Requires of ZArithSel, 152 Require, Import and Export sentences that the release texts do
   not have (57 Import sentences of modules of the merged ck/ files (for example Import C8_5.ASecFacts); 52 release
   sentences with some of their names only; 32 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 7 release sentences (whole, or with
   only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 4 Requires of lib/Symbols.v), in place of 43 of theirs; besides the cited lines,
   the modules with cited lines copy word for word these lines of the same release files (each release line counted
   once): 39 lines of Require and Import sentences; 57 lines of Section, Variable, Variables, Hypothesis and End
   sentences; 3 lines of Let definitions; 8 lines of Unset sentences; 8 lines of Open Scope sentences; and 86 lines of
   Ltac definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 11 release lines
   whose only change is white space (line breaks or indentation), 9 whose only change, apart from white space, is that
   numbers are written as Symbols names, and 31 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (31 lines of Require
   sentences). *)
(* Modified by Theorem Labs, 2026-12: 23 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 8 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the lemmas KG_ctx, KG_t, KG_res and KG_obj name, for each
   written range, the one hypothesis that keeps it apart, with the tactics kpre_store and kws of that file; the tactic
   kind of the section KindsG starts with kpre_store too, through the new tactic kpre, in place of its own first step;
   the disjointness goals of store_prim use lia_d1 of that file, which first gives lia at most one "or" hypothesis,
   after its d1_flat has split the "and" hypotheses; in mid_kit the proof that the call's writes miss the fake stack
   names the hypotheses for each range, with krange of ck/CellLia.v, in place of trying five fixed sets of hypotheses in
   turn; each of store_free and store_freeR splits the cases of the list block and of the global list only for the goals
   that name them, after the goal is split, with kfact_cases of ck/CellLia.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_6.v, SHA-256
   8eff6b382c2bf360095792de45f630dcfbdb1beab0f49a3beca9a30d51dc29ec; items without data of ck/C8_6.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: items that other files hold now left out; loads and names of other files brought
   up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_6_general.v,
   SHA-256 543f96768274dc56118340270b50f609bef5152bec829af41fc9ca92240bf0bc; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C8_6 (AFreeStore). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  RunConst
  StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general
  BothRuntimeState_general2And3More C7_5_general C8_1_general C8_Iface_general.

Module AFreeStore.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  asan_agrees_alloc_forced_only.Lib.LiaTuning asan_agrees_alloc_forced_only.Lib.StoreFast AsanCtrl
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ
    C8_1_general.AFreeRep RunConst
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
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import C7_5_general.AFreeStore.
Lemma farr_vs_user : forall L c'' c0 A k P Psz,
  aregion L c0 <= P -> P + Psz <= aregion L c0 + K_FREEARR_OFF ->
  aregion L c'' + K_FREEARR_OFF <= A -> A + k <= aregion L c'' + K_REGION ->
  A + k <= P \/ P + Psz <= A.
Proof using . ltac2:(PinC.pin_clear []).
  intros L c'' c0 A k P Psz P1 P2 A1 A2. unfold aregion, K_FREEARR_OFF, K_REGION in *. change (2^32) with 4294967296 in *.
  destruct (Z.lt_ge_cases c'' c0); [left| right]; nia.
Qed.
Lemma undist_vs_user : forall L c'' c0 A k P Psz alloc0,
  aregion L c0 <= P -> P + Psz <= aregion L c0 + alloc0 -> alloc0 <= K_FREEARR_OFF ->
  (c'' = c0 -> aregion L c0 + alloc0 <= A) ->
  aregion L c'' <= A -> A + k <= aregion L c'' + K_FREEARR_OFF ->
  A + k <= P \/ P + Psz <= A.
Proof using . ltac2:(PinC.pin_clear []).
  intros L c'' c0 A k P Psz alloc0 P1 P2 AL E A1 A2. unfold aregion, K_FREEARR_OFF, K_REGION in *. change (2^32) with 4294967296 in *.
  destruct (Z.eq_dec c'' c0) as [->|NE]; [right; specialize (E eq_refl); lia|].
  destruct (Z.lt_ge_cases c'' c0); [left| right]; nia.
Qed.
Lemma qaddrs_reslot : forall L ql qz ks, qaddrs L (ql ++ [mkQB (qb_slot qz) ks]) = qaddrs L (ql ++ [qz]).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold qaddrs. rewrite !map_app. reflexivity. Qed.
Lemma qfirst_reslot : forall L ql qz ks, qfirst L (ql ++ [mkQB (qb_slot qz) ks]) = qfirst L (ql ++ [qz]).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold qfirst. rewrite qaddrs_reslot. reflexivity. Qed.
Lemma qlast_reslot : forall L ql qz ks, qlast L (ql ++ [mkQB (qb_slot qz) ks]) = qlast L (ql ++ [qz]).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold qlast. rewrite qaddrs_reslot. reflexivity. Qed.
Lemma qfirst_app_r : forall L qs q, qfirst L (qs ++ [q]) = match qs with [] => abatch_addr L (qb_slot q) | _ => qfirst L qs end.
Proof using . ltac2:(PinC.pin_clear []). intros L [|q0 qs] q; reflexivity. Qed.
Lemma hd_qaddrs : forall L d qs, qs <> [] -> hd d (qaddrs L qs) = qfirst L qs.
Proof using . ltac2:(PinC.pin_clear []). intros L d [|q qs] NE; [congruence| reflexivity]. Qed.
Section CANSEC1.
Context {rc : runConstT}.
Lemma busy_of_xfree : forall L st X p c k n b1 ctx l1 l2 app k24 c' k',
  x_busy X = l1 ++ bfreed p c k n b1 ctx :: l2 -> awf L st X ->
  busy_of (xfree X app c k n b1 ctx l1 l2 k24) c' k' =
    if (negb app) && (K_BATCH_CLASS =? c') && (k24 =? k') then Some (bbatch k24)
    else if (c =? c') && (k =? k') then Some (bquar c k n b1 ctx) else busy_of X c' k'.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros L st X p c k n b1 ctx l1 l2 app k24 c' k' XB WF. unfold xfree. destruct app; cbn [negb andb].
  - apply (busy_of_xquar L st X p c k n b1 ctx l1 l2 XB WF).
  - rewrite busy_of_xbatch'. destruct ((K_BATCH_CLASS =? c') && (k24 =? k')); [reflexivity|].
    apply (busy_of_xquar L st X p c k n b1 ctx l1 l2 XB WF).
Qed.
End CANSEC1.
End AFreeStore.
