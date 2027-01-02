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
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_1.v, SHA-256
   30ae8a5501a230d57daafb3a0d141210d7573a66726440059e7f38fff8c1bb05; items without data of ck/C7_1.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: items that other files hold now left out; loads and names of other files brought
   up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C7_1_general.v,
   SHA-256 1e4b4883d0c3c512892e4cea65f016e559a50a0e6064f9e89dc4c8483a706169; with the module paths of this target. *)
(* 4 modules: definitions, lemmas and tactics that hold no data of the program, from C7_1 (ARepQP, AFreeRep,
   AFreeRep_2, F_acache3). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude LinuxProcessSem.Specs Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  LiaTuning
  RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_13_generalAnd2More
  BothRuntimeState_general
  BothRuntimeState_general2And3More C7_Iface_general C8_1_general C8_Iface_general KitCore_general.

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
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning BothRuntimeState_general.ARepQ
  C7_Iface_general.ARepQ STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C8_1_general.ARepQP.
Lemma qaddrs_app : forall L qs1 qs2, qaddrs L (qs1 ++ qs2) = qaddrs L qs1 ++ qaddrs L qs2.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold qaddrs. apply map_app. Qed.
Lemma qlast_app1 : forall L qs q, qlast L (qs ++ [q]) = abatch_addr L (qb_slot q).
Proof using . ltac2:(PinC.pin_clear []). intros. unfold qlast. rewrite qaddrs_app. cbn [qaddrs map]. apply last_last.
  Qed.
Lemma qfirst_app : forall L qs1 qs2, qs1 <> [] -> qfirst L (qs1 ++ qs2) = qfirst L qs1.
Proof using . ltac2:(PinC.pin_clear [@L]). intros L [|q qs1] qs2 NE; [congruence| reflexivity]. Qed.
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
    C8_13_generalAnd2More.AsanRuntimeState_general.ARep
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame KitCore_general.ARepFrame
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
Import ATypes C8_1_general.AFreeRep.
Section BusyG.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (s0 : bstate) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
Local Abbreviation bany := (C8_1_general.AFreeRep.bany s0 c k n b1 ctx).
Hypothesis XB : x_busy X = l1 ++ bany :: l2.
Local Abbreviation busy_slots_split_g := (C8_1_general.AFreeRep.busy_slots_split_g X s0 c k n b1 ctx l1 l2 XB).
Hypothesis WF : C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L st X.
Lemma any_class : 1 <= c < K_NUM_CLASSES.
Proof using rc L st X s0 c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @s0; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY bany ltac:(rewrite XB; apply in_app_iff; right; left; reflexivity)) as [CL _]. exact CL.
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
Local Abbreviation bfreed := (C8_1_general.AFreeRep.bfreed p c k n b1 ctx).
Local Abbreviation bquar := (C8_1_general.AFreeRep.bquar c k n b1 ctx).
Local Abbreviation xquar := (C8_1_general.AFreeRep.xquar X c k n b1 ctx l1 l2).
Local Abbreviation In_xquar := (C8_1_general.AFreeRep.In_xquar X c k n b1 ctx l1 l2).
Hypothesis XB : x_busy X = l1 ++ bfreed :: l2.
Local Abbreviation busy_slots_split := (C8_1_general.AFreeRep.busy_slots_split X p c k n b1 ctx l1 l2 XB).
Local Abbreviation busy_slots_xquar := (C8_1_general.AFreeRep.busy_slots_xquar X p c k n b1 ctx l1 l2 XB).
Local Abbreviation In_X := (C8_1_general.AFreeRep.In_X X p c k n b1 ctx l1 l2 XB).
Hypothesis WF : C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L st X.
Lemma quar_class : 1 <= c < K_NUM_CLASSES.
Proof using rc L st X p c k n b1 ctx l1 l2 XB WF. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @XB; @WF]).
  destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _).
  destruct (BUSY bfreed ltac:(rewrite XB; apply in_app_iff; right; left; reflexivity)) as [CL _]. exact CL.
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
  C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L s xquar.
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
  unfold C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf. rewrite E1, E2, E5, E6.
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
Section Batch.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (k24 cnt : Z).
Local Abbreviation bbatch := (C8_1_general.AFreeRep.bbatch k24).
Local Abbreviation xbatch := (C8_1_general.AFreeRep.xbatch X k24).
Hypothesis WF : C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L st X.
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
  asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl C8_13_generalAnd2More.AsanRuntimeState_general.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ C8_1_general.ARepQP RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import ATypes C8_1_general.AFreeRep.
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
Local Abbreviation HQ_xquar := (ltac:(let T := type of (C8_1_general.AFreeRep_2.HQ_xquar X p c k n b1 ctx l1 l2 XB) in
  let T := eval fold X1 in T in exact (C8_1_general.AFreeRep_2.HQ_xquar X p c k n b1 ctx l1 l2 XB : T))).
Local Abbreviation HB_xquar := (ltac:(let T := type of (C8_1_general.AFreeRep_2.HB_xquar X p c k n b1 ctx l1 l2 XB) in
  let T := eval fold X1 in T in exact (C8_1_general.AFreeRep_2.HB_xquar X p c k n b1 ctx l1 l2 XB : T))).
Hypothesis WF : C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L st X.
Hypothesis CP : qcoupled L st X Q.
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
  assert (WF1 : C8_13_generalAnd2More.AsanRuntimeState_general.ARep.awf L (set_live (delete p (a_live st)) st) X1).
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
End QUpdates.
End AFreeRep_2.

Module F_acache3.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MemAnd3More.Bytes asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast AFreeModelAnd4More.APrimFacts STRW_memsetAndRunDraw.RunDraw
    KitCore_general.F_acache3
  AsanW.KitCore.F_acache3.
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
Lemma sw32_eq : forall z, sw32 z = bv_swrap 32 z.
Proof using . ltac2:(PinC.pin_clear []).
  intros z. unfold sw32, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. reflexivity.
Qed.
Definition smT (t : Z) : bool := Z.eqb (cb_sm (8 * t)) (smtbl (Z.log2 (8 * t))).
Lemma smT_all : forallb_range smT 65 (Z.to_nat (8192 - 65 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (eq_refl true). Qed.
Lemma size8_t : forall s, 513 <= s <= 65536 -> s mod 8 = 0 -> s = 8 * (s / 8) /\ 65 <= s / 8 <= 8192.
Proof using . intros s R M. Z.div_mod_to_equations. lia. Qed.
Lemma log2_size : forall s, 513 <= s <= 65536 -> 9 <= Z.log2 s <= 16.
Proof using . ltac2:(PinC.pin_clear []).
  intros s R. split.
  - change 9 with (Z.log2 512). apply Z.log2_le_mono. lia.
  - change 16 with (Z.log2 65536). apply Z.log2_le_mono. lia.
Qed.
End F_acache3.
