(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ASecStore.v (release lines
   21-25, 27-31, 33-37, 48-57, 59-66, 68-73, 75-81, 83-88, 91-92, 94-111, 113-119, 121-133, 135-139, 141-160, 162-185,
   187-198, 200-212, 214-240, 242-250, 298-306, 308-389, 392-396, 398-401, 403-419, 444-450, 452-458, 460-466, 468-476,
   478-484, 487-488, 490-491, 493-494, 496-499, 501-502, 504-517, 529-803; addresses written as Symbols names),
   ASF_kit.v (release lines 21-27, 32-38, 40-47, 49-62, 64-89, 91-104, 106-113, 115-136, 138-151, 153-162, 165-175,
   177-199, 201-208, 210-219, 221-266, 268-294, 296-298, 300-339, 341-348, 352-399, 407-429, 431-458; addresses written
   as Symbols names), ASF_fast.v (release lines 34-61, 64-245; addresses written as Symbols names), ASF_refill.v
   (release lines 28-36, 54-67, 69-73, 86-87, 89-95, 97-114, 116-146, 152-489, 491-665; addresses written as Symbols
   names), ASF_store.v (release lines 26-31, 33-41, 59-72, 76-89, 101-110, 112-119, 121-128, 130-138, 140-151, 153-165,
   167-178, 180-190, 192-199, 202-232, 234, 236-250, 262-1267, 1269; addresses written as Symbols names), ASF_mid.v
   (release lines 22-30, 48-61, 73-467; addresses written as Symbols names); in the 6 modules made from release files,
   these sentences that the release texts do not have: 21 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and
   tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in all 6 modules); 30 Local
   redefinitions that set the tactic hooks transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to
   their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 12 other Local
   redefinitions, of transport_chunks and zify_convert_to_euclidean_division_equations_flag, each with the body that a
   release file gives that tactic (6 of them with names in the body written with a longer module path in front, for
   example store_ctx as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); 4
   release sentences in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them
   Local redefinitions); Proof using lines on 91 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which clears
   from the proof's context the section variables that its list does not name, but not one that the goal depends on, nor
   a section Let whose hypotheses all stay; in 3 sentences besides the Local redefinitions, the name F_afree_arep.AHQ
   written with a longer module path in front, as C8_4.F_afree_arep.AHQ; in those modules, besides the Requires of
   ZArithSel, 143 Require, Import and Export sentences that the release texts do not have (56 Import sentences of
   modules of the merged ck/ files (for example Import C8_1.AProto); 46 release sentences with some of their names only;
   26 release sentences (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only is
   written asan_agrees_alloc_forced_only; 9 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW; 6 Requires of
   lib/Symbols.v), in place of 32 of theirs; besides the cited lines, the modules with cited lines copy word for word
   these lines of the same release files (each release line counted once): 32 lines of Require and Import sentences; 108
   lines of Section, Variable, Variables, Hypothesis and End sentences; 10 lines of Let definitions; 6 lines of Unset
   sentences; 6 lines of Open Scope sentences; and 80 lines of Ltac definitions and Ltac redefinitions; outside the
   cited lines, the modules with cited lines hold 6 release lines whose only change is white space (line breaks or
   indentation), 12 whose only change, apart from white space, is that numbers are written as Symbols names, and 30
   whose only change, apart from white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are written as
   paths of asan_agrees_alloc_forced_only (26 lines of Require sentences and 4 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 8 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before;
   6 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the disjointness goals of afree_sec_refill and store_sec use
   lia_d1 of that file, which first gives lia at most one "or" hypothesis, after its d1_flat has split the "and"
   hypotheses; in store_freeS and mid_kitS the proof that the call's writes miss the fake stack names the hypotheses for
   each range, with krange of ck/CellLia.v, in place of trying eight (in mid_kitS six) fixed sets of hypotheses in turn;
   store_freeS splits the cases of the list block and of the global list only for the goals that name them, after the
   goal is split, with kfact_cases of ck/CellLia.v; valid_hulls tries the hypothesis that has the goal's bounds before
   eassumption. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   2 comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_12.v, SHA-256
   3da97bd6efcfc58d5c127874ecd2bb2bee629563f0bde670b0ea09cf2c9fa4de; items without data of ck/C8_12.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: items that other files hold now left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C8_12_general.v, SHA-256
   0516c9be25fed5986cca05bcf2bd761e8107f99334737d05415fbc6d90d1435a; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from C8_12 (ASF_kit, ASF_refill,
   ASF_store). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  LiaTuning RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general
  BothRuntimeState_general2And3More C7_11_generalAndAcache4PShared_general C7_5_general C8_1_general C8_Iface_general.

Module ASF_kit.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ
    C8_1_general.ARepQP
  C8_1_general.AFreeRep RunConst STRW_memsetAndRunDraw.RunDraw.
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
Import ATypes C7_11_generalAndAcache4PShared_general.C7_11_general.ASF_kit.
Section QUpdatesS.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (Q : qconc) (mb ms n : Z).
Let ch := CSec mb ms n.
Hypothesis WF : awf L st X.
Hypothesis CP : qcoupled L st X Q.
Lemma qcoupled_new_sec : forall s' k24 cnt sz ia k,
  c_count (get_cls st K_BATCH_CLASS) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (cnt - 1)) = Some k24 ->
  a_qloc s' = a_qloc st ++ [mkABatch 1 sz [ch]] -> a_qglob s' = a_qglob st ->
  qcoupled L s' (xbatch X k24) (mkQConc (q_loc Q ++ [mkQB k24 [k]]) (q_glob Q) ia (q_pend Q)).
Proof using rc L st X Q mb ms n WF CP. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @Q; @mb; @ms; @n; @WF; @CP]).
  intros s' k24 cnt sz ia k CNT POS NK QL' QG'.
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & _ & BS & _).
  pose proof (k24_not_busy L _ X k24 cnt WF CNT POS NK) as (NB & KR & _).
  eapply (qcoupled_add1_sec L st s' X (xbatch X k24) Q _ mb ms n k [bbatch k24]); try exact CP.
  - cbn [q_loc]. rewrite QL', !length_app. cbn. lia.
  - cbn [q_glob]. rewrite QG'. exact LN2.
  - cbn [q_loc q_glob]. rewrite QL', QG'. rewrite !qentries_app by exact LN1. cbn [qentries combine b_chunks qb_ks app].
    apply Permutation_sym. rewrite <- ?app_assoc. cbn [app]. apply Permutation_middle.
  - cbn [q_loc q_glob map xb_slot bbatch]. rewrite <- app_assoc, !map_app. cbn [map qb_slot app]. apply Permutation_sym.
    apply Permutation_middle.
  - intros y. rewrite (In_xbatch X k24 y). unfold bbatch. split.
    + intros [[-> |H] S]; [cbn in S; discriminate| exact (conj H S)].
    + intros [H S]. split; [right; exact H| exact S].
  - intros y. rewrite (In_xbatch X k24 y). cbn [In]. split.
    + intros [[-> |H] S]; [right; left; reflexivity| left; exact (conj H S)].
    + intros [[H S]|[<-|[]]]; [split; [right; exact H| exact S]| split; [left; reflexivity| reflexivity]].
  - constructor; [| constructor]. cbn. split; [reflexivity|]. split; [reflexivity| lia].
  - intros y Hy Sy Cy Hin. cbn in Hin. destruct Hin as [E|[]]. apply NB.
    unfold busy_slots. rewrite E. apply in_map. apply List.filter_In. split; [exact Hy| rewrite Cy; apply Z.eqb_refl].
  - constructor; [intros []| constructor].
  - reflexivity.
Qed.
End QUpdatesS.
End ASF_kit.

Module ASF_refill.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  C7_11_generalAndAcache4PShared_general.C7_11_general.ASec
    BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP
    C7_11_generalAndAcache4PShared_general.C7_11_general.ASF_kit.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Lemma sec_same0_of : forall st st', sec_same st st' -> sec_same0 st st'.
Proof using . ltac2:(PinC.pin_clear []).
  intros st st' (EN & ER & EP & EL & _). split; [exact EN|]. split; [exact ER|]. split; [exact EP|].
  intros [c n0|mb ms n0] Hs; [discriminate|]. unfold sec_live. split; intros [q Hq]; exists q; [apply (proj1 (EL q mb ms n0)); exact Hq| apply (proj2 (EL q mb ms n0)); exact Hq].
Qed.
End ASF_refill.

Module ASF_store.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
    RegsEquivAnd2More.Frame
  AsanCtrl BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep C8_1_general.AFreeRep
    C7_5_general.AFreeStore.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Ltac kind16 tstack timg tt tch tsh tns tlst teb tgl :=
  cbn [disjoint_from];
  split; [tstack|]; split; [timg|]; split; [timg|]; split; [timg|]; split; [timg|];
  split; [tt|]; split; [tt|]; split; [tt|]; split; [tt|];
  split; [tch|]; split; [tsh|]; split; [tns|]; split; [tns|]; split; [tlst|]; split; [teb|]; split; [tgl|]; exact I.
Definition xfreeS (X : aconc) (app : bool) (k24 : Z) : aconc := if app then X else xbatch X k24.
Lemma xfreeS_free : forall X app k24 c', xc_free (x_cls (xfreeS X app k24) c') = xc_free (x_cls X c').
Proof using . ltac2:(PinC.pin_clear [@lo; @KF]). intros. unfold xfreeS, xbatch. destruct app; cbn; [reflexivity|].
  destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|]; reflexivity. Qed.
Lemma xfreeS_cache : forall X app k24 c',
  xc_cache (x_cls (xfreeS X app k24) c') =
  if (negb app) && (c' =? K_BATCH_CLASS) then removelast (xc_cache (x_cls X K_BATCH_CLASS)) else xc_cache (x_cls X c').
Proof using . ltac2:(PinC.pin_clear [@lo; @KF]).
  intros. unfold xfreeS, xbatch. destruct app; cbn; [reflexivity|]. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|]; reflexivity.
Qed.
Lemma busy_of_xfreeS : forall X app k24 c' k',
  busy_of (xfreeS X app k24) c' k' = if (negb app) && (K_BATCH_CLASS =? c') && (k24 =? k') then Some (bbatch k24) else busy_of X c' k'.
Proof using . ltac2:(PinC.pin_clear [@lo; @KF]).
  intros. unfold xfreeS. destruct app; cbn [negb andb]; [reflexivity|]. apply busy_of_xbatch'.
Qed.
Lemma In_xfreeS : forall X app k24 y, In y (x_busy X) -> In y (x_busy (xfreeS X app k24)).
Proof using . ltac2:(PinC.pin_clear [@lo; @KF]). intros X app k24 y Hy. unfold xfreeS. destruct app; [exact Hy|]. apply
  In_xbatch. right. exact Hy. Qed.
End ASF_store.
