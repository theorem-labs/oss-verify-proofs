(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ASF_storeR.v (release lines
   22-30, 48-61, 63-69, 82-1097; addresses written as Symbols names), ASF_all.v (release lines 47-48, 50-51, 53-96;
   addresses written as Symbols names), AFreeAll.v (release lines 32-50, 52-53, 55-66, 68-112, 114-157, 159-168;
   addresses written as Symbols names), F_ammapz.v (release lines 21, 23, 27-35, 37-133, 135-228), F_alarge.v (release
   lines 21-29, 95, 97, 116-122, 124-136, 157-185, 324-785; 1 name not in the release; addresses written as Symbols
   names), F_acallocS.v (release lines 27, 30-170), F_mmapfnr.v (its Ltac, Require, Import, Unset and Open Scope lines
   only), F_rsrvshadow.v (release lines 28-37), F_amalloc_tailS.v (release lines 19-27, 74-79, 83-101, 105-107, 109-111,
   117-119, 121-139, 141-436; addresses written as Symbols names), AMallocS.v (release lines 23-25, 32-52, 54-69, 71-72,
   83-468; addresses written as Symbols names), F_apoison_remap.v (release lines 19-33, 35-59), AInstanceM.v (release
   lines 22, 24-35, 38, 41-44, 46-53, 55-65, 67-70, 72-83, 85-86, 88-97, 99-128, 130-138, 140-149, 151-161, 163-233,
   235-249, 251-292, 294-306, 308-328, 330-425), AMalloc.v (release lines 28-34), AInstanceF.v (release lines 24, 30-31,
   33-34, 36-39, 53-66, 68-88, 90-112, 114-143, 145-151, 153-172, 174-185, 187-209, 211-228, 230-255, 257-261, 263-270,
   274-315, 317-358, 360-361, 363-503, 506-515, 517-521, 523-524, 526-527, 529-547, 549-556; addresses written as
   Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/CkB/: CkBKit.v (its
   Ltac, Tactic Notation, Require, Import, Unset and Open Scope lines only), AdlB_comb.v (release lines 18-98); the
   Requires of CkBShadow and CkBTables removed, as other Requires of this file already load them (the Imports of
   CkBShadow and CkBTables kept); in the 16 modules made from release files, these sentences that the release texts do
   not have: 57 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis
   selection of ZArithSel (a Require of ZArithSel in 12 of the 16 modules); 68 Local redefinitions that set the tactic
   hooks addr_diff, transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies,
   copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 31 other Local redefinitions, of
   transport_chunks, zify_convert_to_euclidean_division_equations_flag and zify_pre_extra, each with the body that a
   release file gives that tactic (15 of them with names in the body written with a longer module path in front, for
   example store_ctx as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx);
   Local Unset Keyed Unification in 2 modules; Proof using lines on 89 lemmas, each followed by ltac2:(PinC.pin_clear
   [...]), which clears from the proof's context the section variables that its list does not name, but not one that the
   goal depends on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, a name
   written with a longer module path in front (ASec.granules_eq as C8_11.ASec.granules_eq); in those modules, besides
   the Requires of ZArithSel, 274 Require, Import and Export sentences that the release texts do not have (95 Import
   sentences of modules of the merged ck/ files (for example Import C8_1.AProto); 88 release sentences with some of
   their names only; 64 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 8 release sentences (whole, or with
   only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 7 Requires of lib/Symbols.v; 2 Imports by full module path (for example Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.CkB.CkBTables); 10 others (for example
   From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require ARepKit F_apoison)),
   in place of 92 of theirs; in the 16 modules made from release files, against the release texts, leaving out changes
   only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names
   written with a longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics; Local Set and
   Unset Keyed Unification lines; and Section CANSEC, Context and End CANSEC lines): 3 new or changed proofs, in the
   modules F_alarge and AdlB_comb; 1 new or changed lemma statement, in the module F_alarge; 3 other new or changed
   sentences, in the module F_alarge; besides the cited lines, the modules with cited lines copy word for word these
   lines of the same release files (each release line counted once): 67 lines of Require and Import sentences; 75 lines
   of Section, Variable, Variables, Hypothesis and End sentences; 2 lines of Let definitions; 15 lines of Set and Unset
   sentences; 13 lines of Open Scope sentences; and 141 lines of Ltac definitions and Ltac redefinitions; outside the
   cited lines, the modules with cited lines hold 17 release lines whose only change is white space (line breaks or
   indentation), 9 whose only change, apart from white space, is that numbers are written as Symbols names, and 56 whose
   only change, apart from white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are written as paths
   of asan_agrees_alloc_forced_only (56 lines of Require sentences). *)
(* Modified by Theorem Labs, 2026-12: 34 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 13 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; in store_freeRS the proof that the call's writes miss the fake
   stack names the hypotheses for each range, with krange of ck/CellLia.v, in place of trying eight fixed sets of
   hypotheses in turn; store_freeRS splits the cases of the list block and of the global list only for the goals that
   name them, after the goal is split, with kfact_cases of ck/CellLia.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_13.v, SHA-256
   b56b6b9b02d491ef1ce0027a92dbc5a97b86c58e73fe9a32f7c7fbaf8ea728ba and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AInstanceF.v, SHA-256
   c834badb7cfc7fe658f3d72a50fa489a6cb95d9ce2779c837bd88838e7358c87; items without data of ck/C8_13.v; a lemma that used
   the end of the image's shadow is stated for every such end; names of files that are joined now; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_13_facts.v,
   SHA-256 9bc179359d6d3e57e11970c515db2f596415c2a42f8d41bac4ae36ee7e5a7362; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no word or byte of it, from C8_13 (AInstanceM,
   AInstanceF); keep_hulls names addresses of it. *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.Specs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_IfaceHeap C8_11.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells
  MachineStepsAndNumberGoals RegsEquivAnd2More Nodes WalkAndLiaTier0U LiaTuning RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  ABase
  BothRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  AsanStatementsAndWalkKit_general BothRuntimeState_general C8_13_generalAnd2More C8_1_general C8_Iface_general
  KitCore_general.

Module AInstanceM.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude asan_agrees_alloc_forced_only.Lib.LiaTuning
  MemAnd3More.Mem Cells MachineStepsAndNumberGoals.Step AsanCtrl_data.AsanCtrl AsanCtrl BImg
  BothW.ABase BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame
  BothRuntimeState.ARepFrame BothRuntimeState_general.ALayout BothRuntimeState.ALayout
  BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP BothRuntimeState.AHeapP C8_Iface.AHeapP
    BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase
  ATypes C8_Iface_general.ABase C8_Iface.ABase BothRuntimeState.ADepot_iface C8_11.AFakeLaws C8_11.AInstance RunConst
  STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Set Keyed Unification.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Import C8_13_generalAnd2More.C8_13_general.AInstanceM.
Definition img_clear (ACI : list (Z * Z)) (c : Z * Z) : Prop :=
  0 <= snd c /\ fst c + snd c <= BothW.ABase.AIMG_HI /\ aci_clear ACI (fst c) (snd c).
Definition keep_hulls : list (Z * Z) :=
  [(AINSTANCE, 985); (ARELRO_LO, ARELRO_HI - ARELRO_LO);
   (Symbols.AsanUbsan.s__ZN11__sanitizerL26internal_alloc_placeholderE, 0x81030);
   (Symbols.AsanUbsan.s__ZN11__sanitizerL30internal_allocator_initializedE, 4);
   (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p104, 1);
   (Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_p90, 8);
   (Symbols.AsanUbsan.s__ZN14__interception11real_memchrE, 8)].
Class aci_laws (ACI : list (Z * Z)) : Prop := mkACL {
  aci_ok : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <=
    BothW.ABase.AIMG_HI)
    ACI; aci_keep : Forall (img_clear ACI) keep_hulls; aci_rt3 : Forall (img_clear ACI) rt3_hulls; aci_fix : Forall
    (img_clear ACI) fake_fixed; aci_rt : forall L, Forall (fun c => img_clear ACI c \/
      BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L <=
      fst c /\ 0 <= snd c
    /\ fst c + snd c <= BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L + 65536) (rt_hulls L) }.
Section ACI.
Context {ACI : list (Z * Z)} {CL : aci_laws ACI}.
Lemma aci_ok1 : forall iv, In iv ACI -> 0 <= fst iv /\ snd iv <= BothW.ABase.AIMG_HI.
Proof using CL. ltac2:(PinC.pin_clear [@ACI; @CL]).
  intros iv Hin. pose proof (proj1 (Forall_forall _ _) aci_ok iv Hin) as (H1 & _ & H).
  split; [clear -H1; lia | exact H].
Qed.
End ACI.
Lemma wr_of_cells : forall m A cs, rw_cells bsegs m A cs -> wr_at bsegs m A (Z.of_nat (cells_size cs)).
Proof using . intros m A cs [_ W]. exact W. Qed.
Lemma wr_of_azero : forall m A n, azero m A n -> wr_at bsegs m A n.
Proof using . intros m A n [_ W]. exact W. Qed.
Section CANSEC2.
Context {rc : runConstT} {AFK : alayout -> list ablock -> amem -> Prop}.
Lemma hb_cases : forall L st X LB m p A n,
  alayout_ok L -> AREP (AHI AFK) L st X m -> ablocks L st X LB -> In (HB p A n) LB ->
  (exists b, In b (x_busy X) /\ xb_st b = BLive p /\ xb_user L b = A /\ xb_n b = n
      /\ 1 <= xb_class b < K_NUM_CLASSES /\ 1 <= n <= AREQMAX /\ rounded_size n + rz_size n <= size_of_class (xb_class
        b) /\ (a_live st) !! p = Some (CPrim (xb_class b) n) /\ is_primary n = true /\ 0 <= xb_slot b < ndist st
        (xb_class b) /\ aregion L (xb_class b) <= xb_alloc L b /\ xb_alloc L b + size_of_class (xb_class b) <= aregion L
        (xb_class b) + c_allocated_user (get_cls st (xb_class b)) /\ al_res L <= xb_alloc L b /\ xb_alloc L b +
        size_of_class (xb_class b) <= al_res L + 137439023104) \/ (exists mb ms, (a_live st) !! p = Some (CSec mb ms n)
        /\ A = mb + SEC_UOFF /\ sec_wf1 L (CSec mb ms n) /\ is_primary n = false /\ In (CSec mb ms n) (sec_chunks_of
        st)).
Proof using rc AFK. ltac2:(PinC.pin_clear [@rc; @AFK]).
  intros L st X LB m p A n ALO AR BL Hin.
  pose proof AR as AR0. destruct AR0 as (WF & _). pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI &
    PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct (proj1 BL p A n Hin) as [(b & Hb & Sb & Ub & Nb)|(mb & ms & Lp & EA & G)].
  - left. exists b. destruct (BUSY b Hb) as [CLB M]. rewrite Sb in M. destruct M as (N0 & FIT & _ & _ & _ & LV).
    destruct (PERC (xb_class b) CLB) as (Q1 & Q2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & QR).
    pose proof (size_of_class_facts (xb_class b) CLB) as [QS _].
    assert (KB : 0 <= xb_slot b < ndist st (xb_class b)).
    { apply QR. apply in_app_iff. right. apply in_app_iff. right. unfold busy_slots. apply in_map_iff. exists b. split;
      [reflexivity|].
      apply filter_In. split; [exact Hb| apply Z.eqb_refl]. }
    pose proof (slot_in_region L st (xb_class b) (xb_slot b) ltac:(clear -QS; lia) (proj1 Q1) KB) as (P5 & P4 & P0).
    pose proof (ao_space L ALO) as RSP. subst n.
    repeat lazymatch goal with |- _ /\ _ => split end; try assumption; try reflexivity; try (clear -CLB N0 KB; lia).
    all: try (unfold is_primary, needed0, K_MAX_SIZE; apply Z.leb_le; clear -FIT QS; lia).
    all: unfold xb_alloc, aregion, K_REGION, K_FREEARR_OFF, K_NUM_CLASSES in *; clear -P5 P4 Q1 Q2 CLB RSP; lia.
  - right. exists mb, ms. pose proof G as G0. cbn [sec_wf1] in G0. destruct G0 as (_ & _ & _ & _ & _ & G6 & _).
    repeat lazymatch goal with |- _ /\ _ => split end; try assumption.
    unfold sec_chunks_of, achunks. apply List.filter_In. split; [| reflexivity]. apply in_app_iff. left.
    apply in_map_iff. exists (p, CSec mb ms n). split; [reflexivity|]. apply list_elem_of_In. apply elem_of_map_to_list.
      exact Lp.
Qed.
End CANSEC2.
End AInstanceM.

Module AInstanceF.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude asan_agrees_alloc_forced_only.Lib.LiaTuning RegsEquivAnd2More.Frame Lib.Nodes
    AsanCtrl
  AsanEmbed BImg BothW.ABase BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame
  BothRuntimeState_general.ALayout BothRuntimeState.ALayout
    BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP BothRuntimeState.AHeapP
  C8_Iface.AHeapP BothRuntimeState_general2And3More.ABase_general.ABase AsanStatementsAndWalkKit_general.AMalloc_iface
    KitCore_general.ABase ATypes
  C8_Iface_general.ABase C8_Iface.ABase C8_1_general.ARepQP C8_IfaceHeap.ASecFacts C8_11.AFakeLaws C8_11.AInstance
  AInstanceM C8_13_generalAnd2More.C8_13_general.AInstanceM RunConst STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Set Keyed Unification.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Section CANSEC2.
Context {rc : runConstT} {AFK : alayout -> list ablock -> amem -> Prop} {FL : afake_laws AFK}
  {ACI : list (Z * Z)} {CL : aci_laws ACI}.
Lemma aobj_sub_sclr : forall a n A k, aobj a n -> a <= A -> A + k <= a + n ->
  BothRuntimeState_general2And3More.ABase_general.ABase.sclr A k.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros a n A k (_ & _ & _ & HS & _) H1 H2. unfold
  BothRuntimeState_general2And3More.ABase_general.ABase.sclr
  in *. lia. Qed.
Lemma aobj_sub_iclr : forall a n A k, aobj a n -> a <= A -> A + k <= a + n -> iclr A k.
Proof using rc. ltac2:(PinC.pin_clear [@rc]). intros a n A k (_ & HG & _ & _ & HI) H1 H2. unfold iclr in *. lia. Qed.
Variables (L : alayout) (st : astate) (X : aconc) (LB : list ablock) (m m' : amem) (W : list (Z * Z)).
Hypothesis ALO : alayout_ok L.
Hypothesis AR : AREP (AHI AFK) L st X m.
Hypothesis BL : ablocks L st X LB.
Hypothesis HFK : AFK L LB m.
Hypothesis CW : Forall (fun iv => aclient_range ACI LB (ATOP + 4096) (fst iv) (snd iv - fst iv)) W.
Let W' := List.filter nonempty W.
Lemma hb_where : forall p B n, In (HB p B n) LB ->
  (exists c, 1 <= c < K_NUM_CLASSES /\ aregion L c <= B /\ B + n <= aregion L c + c_allocated_user (get_cls st c)
             /\ c_allocated_user (get_cls st c) <= K_FREEARR_OFF /\ 1 <= n)
  \/ (exists mb ms, B = mb + 6144 /\ 1 <= n /\ n + 6144 <= ms /\ sec_wf1 L (CSec mb ms n)).
Proof using rc AFK L st X LB m ALO AR BL. ltac2:(PinC.pin_clear [@rc; @AFK; @L; @st; @X; @LB; @m; @ALO; @AR; @BL]).
  intros p B n Hin.
  destruct (hb_cases L st X LB m p B n ALO AR BL Hin) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & PRIM & KB & P5
    & P4 & R1 & R2)|(mb & ms & Lp & EA & G & PRIM & INC)].
  - left. exists (xb_class b). destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC _ CLB) as (A1 & A2 &
    _).
    pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user in *.
    split; [exact CLB|]. split; [clear -P5 RZ; lia|]. split; [clear -P4 FIT RG; lia|]. split; [unfold K_FREEARR_OFF in
      *; clear -A1 A2; lia| clear -NB; lia].
  - right. exists mb, ms. pose proof G as G0. cbn [sec_wf1] in G0. destruct G0 as (_ & _ & _ & G4 & G5 & G6 & _).
    pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in
      MSR.
    split; [exact EA|]. split; [clear -G5; lia|]. split; [clear -RSR NSE MSR; lia| exact G].
Qed.
Lemma P_obj : forall A k, BothRuntimeState_general2And3More.ABase_general.ABase.sclr A k -> iclr A k -> 0 <= k -> A + k
  <= ATOP ->
  (A + k <= al_fake L \/ al_fake L + 11571200 <= A) ->
  (forall p B n, In (HB p B n) LB -> A + k <= B \/ B + n <= A) ->
  disjoint_from W' A k.
Proof using rc AFK FL ACI CL L LB m W ALO HFK CW. ltac2:(PinC.pin_clear [@rc; @AFK; @FL; @ACI; @CL; @L; @LB; @m; @W;
  @ALO; @HFK; @CW; @W']).
  intros A k HS HI Hk HC HF HB. unfold BothRuntimeState_general2And3More.ABase_general.ABase.sclr, KLS in HS. unfold
    iclr, AIMG_LO, BothW.ABase.AIMG_HI in
    HI. destruct HI as [HA HI].
  subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply
    Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in
    C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold BothW.ABase.AIMG_HI
    in OFKI.
  pose proof (ao_stack L ALO) as (_ & _ & S47 & SB). unfold aobj in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1
    & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 NEV HC. lia.
  - pose proof (proj1 (Forall_forall _ _) aci_ok iv Hiv) as (I0 & _ & I3). unfold BothW.ABase.AIMG_HI in I3. clear -I0
    I1 I2 I3 NEV
    HI. lia.
  - destruct (fk_bounds L LB m cls FA fn HFK Hf) as (_ & K5 & K6). clear -K5 K6 F1 F2 HF NEV Hk. lia.
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + pose proof (HB q B n' Hb) as D. clear -D B1 B2 NEV Hk. lia.
    + destruct (fk_bounds L LB m cls B n' HFK Hb) as (_ & K5 & K6). clear -K5 K6 B1 B2 HF NEV Hk. lia.
  - clear -K5 NEV HS Hk. lia.
  - pose proof (proj1 (Forall_forall _ _) aci_ok iv Hiv) as (I0 & _ & I3). unfold BothW.ABase.AIMG_HI, ASHOFF in *.
    clear -I0 I1 I2
    I3 NEV HS Hk. lia.
  - destruct (fk_bounds L LB m cls FA fn HFK Hf) as (_ & K5 & K6). pose proof OFK as (_ & _ & OFK3 & OFKS & _). unfold
    BothRuntimeState_general2And3More.ABase_general.ABase.sclr, KLS in OFKS.
    unfold ASHOFF in *. clear -K5 K6 F1 F2 OFK3 OFKS OFKI NEV HS Hk. lia.
Qed.
Lemma hb_prim_span : forall p B n c,
  In (HB p B n) LB -> 1 <= c < K_NUM_CLASSES -> aregion L c <= B -> B + n <= aregion L c + c_allocated_user (get_cls st
    c) -> BothRuntimeState_general2And3More.ABase_general.ABase.al_space_beg L + K_REGION <= B /\ B + n <=
      BothRuntimeState_general2And3More.ABase_general.ABase.al_space_beg L +
      K_SPACE_SIZE /\ B + n <= aregion L c +
    K_FREEARR_OFF.
Proof using rc AFK L st X LB m AR. ltac2:(PinC.pin_clear [@rc; @AFK; @L; @st; @X; @LB; @m; @AR]).
  intros p B n c Hin Hc Q1 Q2. destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC c Hc) as (A1 & A2 &
    _).
  unfold aregion, K_NUM_CLASSES, K_REGION, K_SPACE_SIZE, K_FREEARR_OFF in *. change (2^37) with 137438953472. clear -Hc
    Q1 Q2 A1 A2. nia.
Qed.
Lemma hb_clear_obj : forall A k,
  (   (BothRuntimeState_general2And3More.ABase_general.ABase.al_t L <= A /\ A + k <=
    BothRuntimeState_general2And3More.ABase_general.ABase.al_t L + 4096) \/
    (BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L
    <= A /\ A + k <= BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (BothRuntimeState_general2And3More.ABase_general.ABase.al_space_beg L + K_SPACE_SIZE <= A /\ A + k <=
     BothRuntimeState_general2And3More.ABase_general.ABase.al_space_beg L +
     K_SPACE_SIZE + K_SPACE_EXTRA)
   \/ (al_res L <= A /\ A + k <= BothRuntimeState_general2And3More.ABase_general.ABase.al_space_beg L + K_REGION)) ->
  forall p B n, In (HB p B n) LB -> A + k <= B \/ B + n <= A.
Proof using rc AFK L st X LB m ALO AR BL. ltac2:(PinC.pin_clear [@rc; @AFK; @L; @st; @X; @LB; @m; @ALO; @AR; @BL]).
  intros A k HR p B n Hin.
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_ctx_res L ALO) as D_c_res. pose proof (ad_nodes_res L ALO) as
    D_n_res.
  pose proof (ad_store_res L ALO) as D_s_res. pose proof (ad_ptr_res L ALO) as D_p_res. pose proof (ao_space L ALO) as
    RSP. pose proof (ao_res L ALO) as ORS.
  unfold adisj, aobj in *.
  destruct (hb_where p B n Hin) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
  - pose proof (hb_prim_span p B n c Hin Hc Q1 Q2) as (S1 & S2 & S3).
    unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    clear -HR S1 S2 D_t_res D_c_res D_n_res D_s_res D_p_res RSP ORS. lia.
  - cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (Ct & Cc & Cr & Cp & Cn & Cs & _)).
    unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *.
    clear -HR Ct Cc Cr Cp Cn Cs RSP ORS Q2. lia.
Qed.
Lemma hb_clear_fake_obj : forall A k,
  (   (BothRuntimeState_general2And3More.ABase_general.ABase.al_t L <= A /\ A + k <=
    BothRuntimeState_general2And3More.ABase_general.ABase.al_t L + 4096) \/
    (BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L
    <= A /\ A + k <= BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (al_res L <= A /\ A + k <= al_res L + 137439023104)) ->
  A + k <= al_fake L \/ al_fake L + 11571200 <= A.
Proof using rc L ALO. ltac2:(PinC.pin_clear [@rc; @L; @ALO]).
  intros A k HR.
  pose proof (ad_t_fake L ALO) as D1. pose proof (ad_ctx_fake L ALO) as D2. pose proof (ad_nodes_fake L ALO) as D3.
  pose proof (ad_store_fake L ALO) as D4. pose proof (ad_fake_ptr L ALO) as D5. pose proof (ad_fake_res L ALO) as D6.
    unfold adisj in *.
  clear -HR D1 D2 D3 D4 D5 D6. lia.
Qed.
Lemma P_rt : forall A k, 0 <= k ->
  (   (BothRuntimeState_general2And3More.ABase_general.ABase.al_t L <= A /\ A + k <=
    BothRuntimeState_general2And3More.ABase_general.ABase.al_t L + 4096) \/
    (BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L
    <= A /\ A + k <= BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L + 65536)
   \/ (al_nodes L <= A /\ A + k <= al_nodes L + 1048576) \/ (al_store L <= A /\ A + k <= al_store L + 8388608)
   \/ (al_ptr_array L <= A /\ A + k <= al_ptr_array L + 8388608)
   \/ (BothRuntimeState_general2And3More.ABase_general.ABase.al_space_beg L + K_SPACE_SIZE <= A /\ A + k <=
     BothRuntimeState_general2And3More.ABase_general.ABase.al_space_beg L +
     K_SPACE_SIZE + K_SPACE_EXTRA)
   \/ (al_res L <= A /\ A + k <= BothRuntimeState_general2And3More.ABase_general.ABase.al_space_beg L + K_REGION)) ->
  disjoint_from W' A k.
Proof using rc AFK FL ACI CL L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @AFK; @FL; @ACI; @CL; @L;
  @st; @X; @LB; @m; @W; @ALO; @AR; @BL; @HFK; @CW]).
  intros A k Hk HR.
  pose proof (ao_space L ALO) as RSP.
  assert (SUB : exists a n, aobj a n /\ a <= A /\ A + k <= a + n).
  { unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_REGION in HR. change (2^37) with 137438953472 in HR.
    destruct HR as [H|[H|[H|[H|[H|[H|H]]]]]];
      [ exists (BothRuntimeState_general2And3More.ABase_general.ABase.al_t L), 4096 | exists
        (BothRuntimeState_general2And3More.ABase_general.ABase.al_ctx L), 65536 | exists (al_nodes L),
        1048576 | exists (al_store L), 8388608
      | exists (al_ptr_array L), 8388608 | exists (al_res L), 137439023104 | exists (al_res L), 137439023104 ];
      (split; [first [exact (ao_t L ALO) | exact (ao_ctx L ALO) | exact (ao_nodes L ALO) | exact (ao_store L ALO) |
        exact (ao_ptr L ALO) | exact (ao_res L ALO)] |]); clear -H RSP; lia. }
  destruct SUB as (a & n & OA & S1 & S2).
  apply P_obj; [exact (aobj_sub_sclr a n A k OA S1 S2) | exact (aobj_sub_iclr a n A k OA S1 S2) | exact Hk | | |].
  - pose proof OA as (_ & _ & O3 & _). clear -O3 S2. lia.
  - apply hb_clear_fake_obj. unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_REGION in HR. change (2^37) with 137438953472 in HR.
    clear -HR RSP. lia.
  - exact (hb_clear_obj A k HR).
Qed.
Lemma P_reg_hi : forall c A k, 1 <= c < K_NUM_CLASSES -> 0 <= k ->
  aregion L c + c_allocated_user (get_cls st c) <= A -> A + k <= aregion L c + K_REGION -> disjoint_from W' A k.
Proof using rc AFK FL ACI CL L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @AFK; @FL; @ACI; @CL; @L;
  @st; @X; @LB; @m; @W; @ALO; @AR; @BL; @HFK; @CW]).
  intros c A k Hc Hk H1 H2.
  pose proof (ao_res L ALO) as ORS. pose proof (ao_space L ALO) as RSP. unfold aobj in *.
  destruct AR as ((_ & _ & _ & _ & _ & PERC & _) & _). destruct (PERC c Hc) as (A1 & A2 & _).
  assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_res L + 137439023104).
  { unfold aregion, K_NUM_CLASSES, K_REGION in *. clear -Hc RSP. nia. }
  destruct RI as [RI1 RI2]. unfold K_REGION in *. pose proof (ao_res_hi L ALO) as RHI.
  apply P_obj; [unfold BothRuntimeState_general2And3More.ABase_general.ABase.sclr; right; clear -H1 RI1 RHI A1; lia|
    unfold iclr, BothW.ABase.AIMG_HI;
    split; [clear -H1 RI1 RHI A1; lia|
    right; clear -H1 RI1 RHI A1; lia] | exact Hk| atop_facts; clear -H2 RI2 ORS; lia| apply hb_clear_fake_obj; clear -H1
    H2 RI1 RI2 A1; lia|].
  intros p B n Hin. destruct (hb_where p B n Hin) as [(c' & Hc' & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
  - destruct (Z.eq_dec c' c) as [->|NE]; [clear -Q2 H1; lia|].
    destruct (Z.lt_ge_cases c' c) as [LT|GE].
    + right. pose proof (regions_sep L c' c LT) as RS. unfold K_REGION, K_FREEARR_OFF in *. clear -RS Q2 Q3 H1 A1. lia.
    + left. pose proof (regions_sep L c c' ltac:(clear -GE NE; lia)) as RS. unfold K_REGION in *. clear -RS Q1 H2. lia.
  - cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (_ & _ & Cr & _)). clear -Cr RI1 RI2 H1 H2 Q2 A1. lia.
Qed.
Lemma slot_vs_blocks : forall c k p B n, 1 <= c < K_NUM_CLASSES -> 0 <= k < ndist st c -> In (HB p B n) LB ->
  (exists b, busy_of X c k = Some b /\ xb_st b = BLive p /\ B = xb_user L b /\ n = xb_n b)
  \/ (B + n <= aslot_addr L c k \/ aslot_addr L c k + size_of_class c <= B).
Proof using rc AFK L st X LB m ALO AR BL. ltac2:(PinC.pin_clear [@rc; @AFK; @L; @st; @X; @LB; @m; @ALO; @AR; @BL]).
  intros c k p B n Hc Hk Hin.
  pose proof AR as (WF & _). pose proof WF as (_ & _ & _ & _ & _ & PERC & _).
  pose proof (size_of_class_facts c Hc) as [QS _]. destruct (PERC c Hc) as (A1 & A2 & _).
  pose proof (slot_in_region L st c k ltac:(clear -QS; lia) (proj1 A1) Hk) as (P5 & P4 & P0).
  destruct (hb_cases L st X LB m p B n ALO AR BL Hin) as [(b & Hb & Sb & Ub & Nb & CLB & NB & FIT & LV & PRIM & KB & Q5
    & Q4 & R1 & R2)|(mb & ms & Lp & EA & G & PRIM & INC)].
  - destruct (Z.eq_dec (xb_class b) c) as [EC|NC].
    + destruct (Z.eq_dec (xb_slot b) k) as [EK|NK].
      * left. exists b. rewrite <- EC, <- EK. split; [exact (busy_of_of_In L st X b WF Hb)|]. split; [exact Sb|]. split;
        [symmetry; exact Ub| symmetry; exact Nb].
      * right. pose proof (slots_disjoint L c (xb_slot b) k ltac:(clear -KB; lia) ltac:(clear -Hk; lia) NK ltac:(clear
        -QS; lia)) as SD.
        pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user, xb_alloc in
          *. rewrite EC in *.
        clear -SD FIT RG RZ. lia.
    + right. pose proof (rounded_size_ge n) as RG. pose proof (rz_size_ge16 n) as RZ. subst B n. unfold xb_user,
      xb_alloc in *.
      destruct (PERC (xb_class b) CLB) as (B1' & B2' & _). unfold K_FREEARR_OFF in *.
      destruct (Z.lt_ge_cases (xb_class b) c) as [LT|GE].
      * left. pose proof (regions_sep L (xb_class b) c LT) as RS. unfold K_REGION in RS. clear -RS Q4 P5 FIT RG RZ B1'
        B2'. lia.
      * right. pose proof (regions_sep L c (xb_class b) ltac:(clear -GE NC; lia)) as RS. unfold K_REGION in RS. clear
        -RS Q5 P4 A1 A2 RZ. lia.
  - right. cbn [sec_wf1] in G. destruct G as (_ & _ & _ & G4 & G5 & G6 & (_ & _ & Cr & _)). subst B. unfold SEC_UOFF.
    pose proof (sec_facts n ltac:(clear -G5; lia) G6) as (_ & _ & _ & RSR & _ & NSE & _ & MSR & _). rewrite <- G4 in
      MSR.
    pose proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS. unfold aobj in ORS.
    assert (RI : al_res L <= aregion L c /\ aregion L c + K_REGION <= al_res L + 137439023104) by (unfold aregion,
      K_NUM_CLASSES, K_REGION in *; clear -Hc RSP; nia).
    unfold K_REGION, K_FREEARR_OFF in *. clear -Cr RI P5 P4 A1 A2 G5 RSR NSE MSR. lia.
Qed.
(* simg stands for the end of the shadow of the program's image *)
Section P_SH.
Variable simg : Z.
Hypothesis simg_res : simg <= shad (al_res L).
Hypothesis P_sh : forall A k, simg <= A -> 0 <= k -> A + k <= shad ATOP ->
  (A + k <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= A) ->
  disjoint_from W' A k.
Lemma P_sh_res : forall A k, shad (al_res L) <= A -> 0 <= k -> A + k <= shad (al_res L + 137439023104) -> disjoint_from
  W' A k.
Proof using ALO simg_res P_sh.
  intros A k H1 Hk H2. pose proof (ao_res L ALO) as ORS. pose proof (ao_fake L ALO) as OFK. pose proof (ad_fake_res L
    ALO) as D. pose proof (ao_res_hi L ALO) as RHI. unfold aobj, adisj in *.
  assert (SR : shad (al_res L + 137439023104) <= shad ATOP
               /\ (shad (al_res L + 137439023104) <= shad (al_fake L) \/ shad (al_fake L + 11571200) <= shad (al_res
                 L))).
  { rewrite !shad_div. unfold ASHOFF. clear -ORS OFK D RHI. Z.div_mod_to_equations. lia. }
  apply P_sh; clear -SR simg_res H1 Hk H2; lia.
Qed.
End P_SH.
Lemma P_dtls : forall A k, al_dtls L <= A -> 0 <= k -> A + k <= al_dtls L + 4096 -> disjoint_from W' A k.
Proof using rc AFK FL ACI CL L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @AFK; @FL; @ACI; @CL; @L;
  @st; @X; @LB; @m; @W; @ALO; @AR; @BL; @HFK; @CW]).
  intros A k H1 Hk H2.
  pose proof (ao_dtls L ALO) as OD. pose proof (ad_fake_dtls L ALO) as D1. pose proof (ad_dtls_res L ALO) as D2. pose
    proof (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS.
  unfold aobj, adisj in *.
  apply P_obj; [exact (aobj_sub_sclr _ _ A k (ao_dtls L ALO) H1 H2)| exact (aobj_sub_iclr _ _ A k (ao_dtls L ALO) H1
    H2)| exact Hk| clear -H2 OD; lia| clear -H1 H2 D1; lia|].
  intros p B n Hin. destruct (hb_where p B n Hin) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & -> & Q1 & Q2 & Q3)].
  - pose proof (hb_prim_span p B n c Hin Hc Q1 Q2) as (S1 & S2 & S3). unfold K_REGION, K_SPACE_SIZE in *. change (2^37)
    with 137438953472 in *.
    clear -H1 H2 S1 S2 D2 RSP ORS. lia.
  - cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & Cd)). clear -H1 H2 Cd Q2.
    lia.
Qed.
Lemma P_fakehdr : disjoint_from W' (al_fake L) 36864.
Proof using rc AFK FL ACI CL L st X LB m W ALO AR BL HFK CW. ltac2:(PinC.pin_clear [@rc; @AFK; @FL; @ACI; @CL; @L;
  @st; @X; @LB; @m; @W; @ALO; @AR; @BL; @HFK; @CW; @W']).
  subst W'. apply disjoint_from_Forall. apply Forall_forall. intros [lo hi] Hin.
  apply List.filter_In in Hin. destruct Hin as [Hin NEV]. unfold nonempty in NEV. cbn [fst snd] in NEV |- *. apply
    Z.ltb_lt in NEV.
  pose proof (proj1 (Forall_forall _ _) CW _ Hin) as C. unfold aclient_range, aclient_app_range in C. cbn [fst snd] in
    C.
  change (2^47)%Z with 140737488355328%Z in C. unfold ASHOFF in C.
  pose proof (ao_fake L ALO) as OFK. pose proof (aobj_img _ _ OFK ltac:(clear; lia)) as OFKI. unfold BothW.ABase.AIMG_HI
    in OFKI.
  pose proof OFK as (_ & _ & _ & OFKS & _). unfold BothRuntimeState_general2And3More.ABase_general.ABase.sclr, KLS in
    OFKS.
  pose proof (ao_stack L ALO) as (_ & _ & S47 & SB). unfold aobj in *.
  destruct C as [[K1|[(iv & Hiv & I1 & I2)|(cls & FA & fn & Hf & F1 & F2)]] | [(b & Hb & B1 & B2) | [K5|[(iv & Hiv & I1
    & I2)|(cls & FA & fn & Hf & F1 & F2)]]]].
  - clear -K1 SB NEV OFK. lia.
  - destruct (aci_ok1 iv Hiv) as [_ I3]. unfold BothW.ABase.AIMG_HI in I3. clear -I1 I2 I3 NEV OFK OFKI. lia.
  - destruct (fk_bounds L LB m cls FA fn HFK Hf) as (_ & K5 & _). clear -K5 F1 F2 NEV. lia.
  - destruct b as [[q|cls] B n']; cbn [ab_addr ab_size] in *.
    + pose proof (hb_clear_fake_obj) as _. destruct (hb_where q B n' Hb) as [(c & Hc & Q1 & Q2 & Q3 & Q4)|(mb & ms & ->
      & Q1 & Q2 & Q3)].
      * pose proof (hb_prim_span q B n' c Hb Hc Q1 Q2) as (S1 & S2 & _). pose proof (ad_fake_res L ALO) as D. pose proof
        (ao_space L ALO) as RSP. pose proof (ao_res L ALO) as ORS.
        unfold adisj, aobj, K_REGION, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *. clear -S1 S2 D RSP ORS B1
          B2 NEV. lia.
      * cbn [sec_wf1] in Q3. destruct Q3 as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & Cf & _)). clear -Cf B1 B2
        NEV Q2. lia.
    + destruct (fk_bounds L LB m cls B n' HFK Hb) as (_ & K5 & _). clear -K5 B1 B2 NEV. lia.
  - clear -K5 NEV OFK OFKS. lia.
  - destruct (aci_ok1 iv Hiv) as [I0 I3]. unfold BothW.ABase.AIMG_HI in *. clear -I0 I1 I2 I3 NEV OFK OFKS OFKI. lia.
  - destruct (fk_bounds L LB m cls FA fn HFK Hf) as (_ & K5 & K6).
    clear -K5 K6 F1 F2 OFK OFKS NEV. lia.
Qed.
End CANSEC2.
End AInstanceF.
