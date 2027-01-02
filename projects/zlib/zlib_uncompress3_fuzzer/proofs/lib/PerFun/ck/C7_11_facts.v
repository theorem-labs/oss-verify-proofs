(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_arefill.v (release lines 21-29, 77,
   79, 82-91, 93-94, 99-114, 116-124, 126-127, 129-133, 135-139, 141-146, 148-152, 158-162, 164-254, 256-262, 264-265,
   267-310, 312-479, 481-485, 487-492, 494-632, 639-752; addresses written as Symbols names), ARefillP.v (release lines
   22, 24-25, 27-32, 34-38, 40-47, 49-57, 59-65, 67-74, 76-86, 88-93, 95-100, 102-103, 105-113, 115-116, 118-122,
   124-131, 134-141, 143-165, 171-186, 188-191, 193-194, 196-197, 201-208, 215-244, 249-254, 256-261, 263-337, 339-745,
   750-847, 850-851), ACallocG.v (release lines 22-23, 26-33, 40-57, 59-105, 107-221; addresses written as Symbols
   names), AFreeRefillP.v (release lines 30-31, 33-34, 36-79; addresses written as Symbols names), AMallocPG.v (release
   lines 26-39, 41-53, 55-83, 85-94, 96-106, 108-109, 113-120, 123-137, 148-579; addresses written as Symbols names),
   ASec.v (release lines 20-21, 24-34, 36-40, 42-43, 45-49, 51-67, 69-75, 77-83, 86-98, 100, 102-103, 105; addresses
   written as Symbols names), ASecFrame.v (release lines 19-30, 32-35, 55-65, 67-80, 82-93, 95-112, 114-125, 127-142,
   157-164, 166-187, 190-238, 241-243), AInstance.v (release lines 19-20, 22, 24-27, 29-37, 39-42), ASecStore.v (release
   lines 21-25, 27-31, 33-37, 48-57, 59-66, 68-73, 75-81, 83-88, 91-92, 94-111, 113-119, 121-133, 135-139, 141-160,
   162-185, 187-198, 200-212, 214-240, 242-250, 298-306, 308-389, 392-396, 398-401, 403-419, 444-450, 452-458, 460-466,
   468-476, 478-484, 487-488, 490-491, 493-494, 496-499, 501-502, 504-517, 529-803; addresses written as Symbols names),
   ASF_kit.v (release lines 21-27, 32-38, 40-47, 49-62, 64-89, 91-104, 106-113, 115-136, 138-151, 153-162, 165-175,
   177-199, 201-208, 210-219, 221-266, 268-294, 296-298, 300-339, 341-348, 352-399, 407-429, 431-458; addresses written
   as Symbols names), ASF_fast.v (release lines 34-61, 64-245; addresses written as Symbols names); the Require of
   APoisonR_iface removed, as another of its Requires already loads it (the Import of APoisonR_iface kept); in the 11
   modules made from release files, these sentences that the release texts do not have: 39 Local redefinitions of lia,
   lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis selection of ZArithSel (a Require of
   ZArithSel in all 11 modules); 56 Local redefinitions that set the tactic hooks acc_facts, transport_after_call,
   zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the
   Defaults_ modules of ck/C7_1.v; 22 other Local redefinitions, of transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (11 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); Proof using lines on 157
   lemmas, 154 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's context the section
   variables that its list does not name, but not one that the goal depends on, nor a section Let whose hypotheses all
   stay; in 2 sentences besides the Local redefinitions, the name ARefill_iface.refill_ret written with a longer module
   path in front, as C7_1.ARefill_iface.refill_ret; in those modules, besides the Requires of ZArithSel, 142 Require,
   Import and Export sentences that the release texts do not have (67 Import sentences of modules of the merged ck/
   files (for example Import C78.WStr); 67 release sentences with some of their names only; 7 Requires of lib/Symbols.v;
   1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.APoisonR_iface)), in place of 14 of
   theirs; in the 11 modules made from release files, against the release texts, leaving out changes only of white space
   or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names written with a
   longer module path; Proof using lines; pin_clear steps; and Local redefinitions of tactics): 9 new or changed proofs,
   in the module F_arefill; 3 new or changed lemma statements, in the module F_arefill; besides the cited lines, the
   modules with cited lines copy word for word these lines of the same release files (each release line counted once):
   103 lines of Require and Import sentences; 136 lines of Section, Variable, Variables, Hypothesis and End sentences;
   14 lines of Let definitions; 11 lines of Unset sentences; 11 lines of Open Scope sentences; and 44 lines of Ltac
   definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 15 release lines whose
   only change is white space (line breaks or indentation), and 6 whose only change, apart from white space, is that
   numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 25 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 11 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the lemmas RK_img, RK_obj, RK_tlow, RK_thigh, RK_tstat, RK_rec
   and RK_slots name, for each written range, the one hypothesis that keeps it apart, with the tactics kpre_refill and
   kws of that file; the tactic kind starts with kpre_refill too, through the new tactic kpre, in place of its own first
   step; the disjointness goals of store_sec use lia_d1 of that file, which first gives lia at most one "or" hypothesis,
   after its d1_flat has split the "and" hypotheses; valid_hulls tries the hypothesis that has the goal's bounds before
   eassumption. *)
(* Modified by Theorem Labs, 2026-12: the tactic kind proves each written range with lia_d1 of ck/CellLia.v in place of
   lia; a comment is added. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 7 comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_11.v, SHA-256
   eea6a27b9a882d2594b6eca331bd76f8f051363521a4bf2df8401b6e1b243622 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepExt.v, SHA-256
   72e532769c16896f87bb1f6f4b1a7621f95f8dfdd303f60b262d2dc2af32b18a; items without data of ck/C7_11.v; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C7_11_facts.v,
   SHA-256 45add884435f9f5ada291a6c99277bc935fdd8bfa1dc11cefb297cf9d75f1e24; with the module paths of this target. *)
(* 5 modules: statements about the program's image that state no address, word or byte of it, from C7_11 (ASec,
   ASecFrame, ASecFrame_2, ASecStore, ASF_kit). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  Nodes LiaTuning RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase
  AsanRuntimeState AsanStatementsAndWalkKit KitCore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C8_13_generalAnd2More AsanStatementsAndWalkKit_general BothRuntimeState_general
  C7_11_generalAndAcache4PShared_general C7_5_general C8_Iface_general KitCore_general.

Module ASec.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude AsanCtrl AsanW.AImg BothRuntimeState_general2And3More.ABase_general.ABase
    AsanW.ABase ATypes
  AsanRuntimeState.ALayout AsanRuntimeState.AHeapP RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import C7_11_generalAndAcache4PShared_general.C7_11_general.ASec.
Section CANSEC1.
Context {rc : runConstT}.
Definition asec_wf (L : alayout) (st : astate) (cs : list achunk) : Prop :=
     alayout_ok L
  /\ a_ptr_array st = al_ptr_array L
  /\ (a_nres st mod 16384 = 0 /\ 0 <= a_nres st <= 1048576) /\ Z.of_nat (length cs) = a_nsec st /\ 0 <= a_nsec st <= a_nres st
  /\ Forall (sec_wf1 L) cs /\ sec_disjoint cs.
End CANSEC1.
End ASec.

Module ASecFrame.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude asan_agrees_alloc_forced_only.Lib.LiaTuning RegsEquivAnd2More.Frame Lib.Nodes
  AsanCtrl_data.AsanCtrl AsanCtrl AsanW.AImg AsanW.ABase AsanW.KitCore.ABase KitCore_general.ABase
  AsanRuntimeState.ALayout AsanRuntimeState.AHeapP RunConst STRW_memsetAndRunDraw.RunDraw.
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
Section CANSEC1.
Context {rc : runConstT}.
Lemma su_disjoint : forall L W A k,
  sec_untouched L W -> Forall (fun iv => fst iv < snd iv) W -> 0 < k ->
  (forall a, A <= a < A + k -> aknown L a -> False) ->
  disjoint_from W A k.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @L; @W; @SU; @NE; @ALO]).
  intros L W A k SU NE Hk CL. induction W as [|[lo hi] W IH]; cbn; [exact I|].
  inversion SU as [|x l Hx Hl]; subst. inversion NE as [|x' l' Hn Hnl]; subst. split; [| apply IH; [exact Hl| exact Hnl]].
  cbn [fst snd] in Hx, Hn.
  destruct (Z_lt_le_dec lo (A + k)) as [L1|L1]; [| left; lia].
  destruct (Z_lt_le_dec A hi) as [L2|L2]; [| right; lia].
  exfalso. apply (CL (Z.max A lo)); [lia|]. apply Hx. lia.
Qed.
Lemma sec_untouched_filter : forall L W, sec_untouched L W -> sec_untouched L (List.filter nonempty W).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @L; @W; @SU; @ALO]). intros L W SU. unfold sec_untouched in *. rewrite
  Forall_forall in SU |- *. intros iv Hin. apply SU. apply List.filter_In in Hin. tauto. Qed.
End CANSEC1.
Ltac layout_with L ALO :=
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & _); pose proof (ao_space L ALO) as RSP; pose proof (ao_res_hi L ALO) as ORH;
  pose proof (ao_t L ALO) as (_ & OT1 & OT2 & OTs & OTi);
  let OC := fresh in pose proof (ao_ctx L ALO) as OC; pose proof (aobj_img _ _ OC ltac:(lia)) as OCI; destruct OC as (_ & OC1 & OC2 & OCs & _);
  pose proof (ao_res L ALO) as (_ & OR1 & OR2 & _ & _);
  let ON := fresh in pose proof (ao_nodes L ALO) as ON; pose proof (aobj_img _ _ ON ltac:(lia)) as ONI; destruct ON as (_ & ON1 & ON2 & ONs & _);
  let OS := fresh in pose proof (ao_store L ALO) as OS; pose proof (aobj_img _ _ OS ltac:(lia)) as OSI; destruct OS as (_ & OS1 & OS2 & OSs & _);
  let OFK := fresh in pose proof (ao_fake L ALO) as OFK; pose proof (aobj_img _ _ OFK ltac:(lia)) as OFI; destruct OFK as (OF0 & OF1 & OF2 & OFs & _);
  pose proof (ao_dtls L ALO) as (_ & OD1 & OD2 & ODs & ODi);
  let OP := fresh in pose proof (ao_ptr L ALO) as OP; pose proof (aobj_img _ _ OP ltac:(lia)) as OPI; destruct OP as (_ & OP1 & OP2 & OPs & _);
  pose proof atop_range as ATR; pose proof ATOP_al16 as ATA;
  unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN in SP2, SP3; change (2^37) with 137438953472 in SP2;
  unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in *.
End ASecFrame.

Module ASecFrame_2.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude asan_agrees_alloc_forced_only.Lib.LiaTuning RegsEquivAnd2More.Frame Lib.Nodes
    AsanCtrl
  AsanEmbed AsanW.AImg BothRuntimeState_general2And3More.ABase_general.ABase AsanW.ABase ATypes AsanW.KitCore.ABase
    KitCore_general.ABase
  KitCore_general.ARepFrame BothRuntimeState_general.ALayout AsanRuntimeState.ALayout AsanRuntimeState.AHeapP RunConst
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
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Import C7_11_generalAndAcache4PShared_general.C7_11_general.ASecFrame.
Section Geo.
Context {rc : runConstT}.
Variable L : alayout.
Hypothesis ALO : alayout_ok L.
Ltac layout := ASecFrame.layout_with L ALO.
Lemma clear_ptr : forall a, al_ptr_array L <= a < al_ptr_array L + 8388608 -> aknown L a -> False.
Proof using rc L ALO. ltac2:(PinC.pin_clear [@rc; @L; @ALO]).
  intros a Ha K. layout.
  pose proof (ad_t_ptr L ALO) as X1. pose proof (ad_ctx_ptr L ALO) as X2. pose proof (ad_ptr_res L ALO) as X3. pose proof (ad_nodes_ptr L ALO) as X4.
  pose proof (ad_store_ptr L ALO) as X5. pose proof (ad_fake_ptr L ALO) as X6. pose proof (ad_dtls_ptr L ALO) as X7.
  unfold adisj, aknown, KLS, AIMG_HI, AIMG_LO, AINSTANCE, K_SPACE_SIZE, K_SPACE_EXTRA in *. rewrite !shad_div in K. unfold ASHOFF in K.
  destruct K as [K|[K|[K|[K|K]]]].
  - clear -K Ha OPI OPs SP1 SP2 ATR ATA. Z.div_mod_to_equations. lia.
  - clear -K Ha SP1 OPs OP2 ATR SP2. Z.div_mod_to_equations. lia.
  -
    clear -K Ha OF1 OF2 OPs ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Ha OPs OP2 ATR ATA SP1 SP2. Z.div_mod_to_equations. lia.
  - clear -K Ha OP2 X1 X2 X3 X4 X5 X6 X7 RSP SP1 SP2 ATR ATA. lia.
Qed.
End Geo.
Section WithLayout.
Context {rc : runConstT}.
Local Abbreviation su_disjoint := (ASecFrame.su_disjoint (rc:=rc)).
Local Abbreviation sec_untouched_filter := (ASecFrame.sec_untouched_filter (rc:=rc)).
Variables (L : alayout) (W0 : list (Z * Z)).
Hypothesis SU0 : sec_untouched L W0.
Let W := List.filter nonempty W0.
Let SU : sec_untouched L W := sec_untouched_filter L W0 SU0.
Let NE : Forall (fun iv => fst iv < snd iv) W := nonempty_filter W0.
Hypothesis ALO : alayout_ok L.
Lemma D_ptr : forall A k, al_ptr_array L <= A -> A + k <= al_ptr_array L + 8388608 -> 0 < k -> disjoint_from W A k.
Proof using rc L W0 SU0 ALO. ltac2:(PinC.pin_clear [@rc; @L; @W0; @SU0; @ALO; @SU; @NE]). intros A k H1 H2 H3. apply
  (su_disjoint L); [exact SU| exact NE| exact H3|]. intros a Ha. apply (clear_ptr L ALO). lia. Qed.
End WithLayout.
End ASecFrame_2.

Module ASecStore.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl_data.AsanCtrl AsanCtrl
  AsanEmbed AsanW.AImg AsanW.ABase BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP
    AsanStatementsAndWalkKit_general.AMalloc_iface
  AsanStatementsAndWalkKit.AMalloc_iface ATypes KitCore_general.ABase C7_Iface.ABase AsanW.KitCore.ASecFacts
  C7_5_general.ASecModel RunConst STRW_memsetAndRunDraw.RunDraw.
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
Import C7_11_generalAndAcache4PShared_general.C7_11_general.ASecStore.
Section Valid.
Context {rc : runConstT}.
Variables (L : alayout) (RESV : list (Z * Z)) (st : astate) (n a : Z).
Let ms := sec_map_size n.
Hypothesis N : 1 <= n <= AREQMAX.
Hypothesis PRIM : is_primary n = false.
Hypothesis FR : sfresh RESV st n a = true.
Hypothesis ROK : aresv_ok L RESV.
Lemma valid_geo : a mod 4096 = 0 /\ ablk a (a + ms) /\ a + ms <= ATOP /\ 0 < ms /\ ms = sec_map_size n.
Proof using rc L RESV st n a N PRIM FR ROK. ltac2:(PinC.pin_clear [@rc; @L; @RESV; @st; @n; @a; @N; @PRIM; @FR; @ROK;
  @ms; @WTF; @ALO]).
  destruct (sfresh_true_facts RESV st n a FR) as (_ & _ & AV & _ & POS & AL & TOPB & _).
  pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSB).
  destruct ROK as (R1 & R2 & _).
  pose proof (pcov_clear _ _ _ _ _ R1 AV ltac:(unfold AIMG_HI; clear; lia) ltac:(clear -MSB; lia)) as C1.
  pose proof (pcov_clear _ _ _ _ _ R2 AV ltac:(clear; lia) ltac:(clear -MSB; lia)) as C2.
  subst ms. split; [exact AL|]. split; [| split; [exact TOPB| split; [clear -MSB; lia| reflexivity]]].
  unfold ablk, KLS. unfold AIMG_HI in *. clear -C1 C2 POS TOPB MSB. lia.
Qed.
Lemma valid_chunks : Forall (fun ch => a + ms <= sec_mb ch \/ sec_mb ch + sec_ms ch <= a) (sec_chunks_of st).
Proof using rc L RESV st n a N PRIM FR ROK. ltac2:(PinC.pin_clear [@rc; @L; @RESV; @st; @n; @a; @N; @PRIM; @FR; @ROK;
  @WTF; @ALO]).
  destruct (sfresh_true_facts RESV st n a FR) as (_ & _ & _ & AV & _ & _ & _ & _).
  apply Forall_forall. intros ch Hin. destruct ch as [c k|mb ms' k]; cbn [sec_mb sec_ms].
  - pose proof valid_geo as (_ & G & _). pose proof (ablk_lin _ _ G) as (_ & G0 & _). right. clear -G0. lia.
  - pose proof (avoids_all_In _ _ _ _ AV (sec_chunk_in_ranges st mb ms' k Hin)) as D. cbn [fst snd] in D. exact D.
Qed.
End Valid.
End ASecStore.

Module ASF_kit.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude AsanCtrl AsanW.AImg AsanW.ABase C8_Iface_general.ABase
  C8_13_generalAnd2More.AsanRuntimeState_general.ARep BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP
    AsanRuntimeState.AHeapP C8_Iface_general.AHeapP
  C7_Iface.AHeapP ASec C7_11_generalAndAcache4PShared_general.C7_11_general.ASec RunConst.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import ZArithSel C7_11_generalAndAcache4PShared_general.C7_11_general.ASF_kit.
Section CANSEC1.
Context {rc : runConstT}.
Lemma freed_block_sec : forall L st X LB (p : aptr) mb ms n A n',
  awf L st X -> ablocks L st X LB -> In (HB p A n') LB -> (a_live st) !! p = Some (CSec mb ms n) ->
  A = mb + SEC_UOFF /\ n' = n /\ sec_wf1 L (CSec mb ms n).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @mb; @ms; @n; @WF]).
  intros L st X LB p mb ms n A n' WF (BH & _) Hin LIVE.
  destruct (BH p A n' Hin) as [(y & Hy & Sy & Uy & Ny)|(mb' & ms' & Lp & EA & G)].
  - exfalso. destruct WF as (_ & _ & _ & _ & _ & _ & _ & BUSY & _). destruct (BUSY y Hy) as [_ M]. rewrite Sy in M.
    destruct M as (_ & _ & _ & _ & _ & M6). rewrite LIVE in M6. discriminate.
  - rewrite LIVE in Lp. injection Lp as <- <- <-. split; [exact EA|]. split; [reflexivity| exact G].
Qed.
Lemma sec_not_live_after : forall L st cs (p : aptr) mb ms n s,
  asec_wf L st cs -> Permutation cs (sec_chunks_of st) ->
  (a_live st) !! p = Some (CSec mb ms n) -> a_live s = delete p (a_live st) ->
  ~ sec_live s (CSec mb ms n).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @L; @st; @mb; @ms; @n]).
  intros L st cs p mb ms n s WFS PC LIVE EL [q Hq]. rewrite EL in Hq.
  apply lookup_delete_Some in Hq. destruct Hq as [NE Hq].
  destruct WFS as (_ & _ & _ & _ & _ & _ & [ND _]).
  pose proof (map_to_list_delete (a_live st) p (CSec mb ms n) LIVE) as P1.
  assert (Hq' : delete p (a_live st) !! q = Some (CSec mb ms n)) by (rewrite lookup_delete_ne by exact NE; exact Hq).
  pose proof (map_to_list_delete (delete p (a_live st)) q (CSec mb ms n) Hq') as P2.
  assert (P : Permutation ((p, CSec mb ms n) :: (q, CSec mb ms n) :: map_to_list (delete q (delete p (a_live st)))) (map_to_list (a_live st))).
  { eapply Permutation_trans; [apply perm_skip; exact P2| exact P1]. }
  apply (Permutation_map snd) in P. cbn [map snd] in P. apply filter_is_sec_perm in P. cbn [List.filter is_sec] in P.
  assert (P3 : Permutation (CSec mb ms n :: CSec mb ms n :: List.filter is_sec (map snd (map_to_list (delete q (delete p (a_live st)))))
                                 ++ List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st))) cs).
  { eapply Permutation_trans; [| apply Permutation_sym; exact PC]. unfold sec_chunks_of, achunks. rewrite filter_is_sec_app.
    change (CSec mb ms n :: CSec mb ms n :: List.filter is_sec (map snd (map_to_list (delete q (delete p (a_live st))))) ++ List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st)))
      with ((CSec mb ms n :: CSec mb ms n :: List.filter is_sec (map snd (map_to_list (delete q (delete p (a_live st)))))) ++ List.filter is_sec (flat_map b_chunks (a_qloc st ++ a_qglob st))).
    apply Permutation_app_tail. exact P. }
  pose proof (Permutation_NoDup (Permutation_sym P3) ND) as ND2. cbn [app] in ND2.
  inversion ND2 as [|x l NI ND3]; subst. apply NI. left. reflexivity.
Qed.
End CANSEC1.
End ASF_kit.
