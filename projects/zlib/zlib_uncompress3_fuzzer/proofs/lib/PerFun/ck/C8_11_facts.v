(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: F_aensure.v (release lines 66,
   68, 71-79, 81-97, 99-101, 103-122, 124-125, 127-346; addresses written as Symbols names), F_apopulate.v (release
   lines 48-56, 132, 134, 137-143, 178-179, 183-184, 547-583, 970-1151; 1 name not in the release; addresses written as
   Symbols names), F_agetfrom.v (release lines 21-29, 95-99, 101-102, 104-111, 113-132, 134-148, 150-155, 157, 159,
   162-224, 226-236, 238-320, 322-323, 325-327, 329-333, 335-377, 379-741; addresses written as Symbols names),
   F_arefill.v (release lines 21-29, 77, 79, 82-91, 93-94, 99-114, 116-124, 126-127, 129-133, 135-139, 141-146, 148-152,
   158-162, 164-254, 256-262, 264-265, 267-310, 312-479, 481-485, 487-492, 494-632, 639-752; addresses written as
   Symbols names), ARefillP.v (release lines 22, 24-25, 27-32, 34-38, 40-47, 49-57, 59-65, 67-74, 76-86, 88-93, 95-100,
   102-103, 105-113, 115-116, 118-122, 124-131, 134-141, 143-165, 171-186, 188-191, 193-194, 196-197, 201-208, 215-244,
   249-254, 256-261, 263-337, 339-745, 750-847, 850-851), ACallocG.v (release lines 22-23, 26-33, 40-57, 59-105,
   107-221; addresses written as Symbols names), AFreeRefillP.v (release lines 30-31, 33-34, 36-79; addresses written as
   Symbols names), AMallocPG.v (release lines 26-39, 41-53, 55-83, 85-94, 96-106, 108-109, 113-120, 123-137, 148-579;
   addresses written as Symbols names), ASec.v (release lines 20-21, 24-34, 36-40, 42-43, 45-49, 51-67, 69-75, 77-83,
   86-98, 100, 102-103, 105; addresses written as Symbols names), ASecFrame.v (release lines 19-30, 32-35, 55-65, 67-80,
   82-93, 95-112, 114-125, 127-142, 157-164, 166-187, 190-238, 241-243), AInstance.v (release lines 19-20, 22, 24-27,
   29-37, 39-42); in the 11 modules made from release files, these sentences that the release texts do not have: 39
   Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run the hypothesis selection of
   ZArithSel (a Require of ZArithSel in all 11 modules); 56 Local redefinitions that set the tactic hooks acc_facts,
   transport_after_call, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed
   with _default) in the Defaults_ modules of ck/C8_1.v; 22 other Local redefinitions, of transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (11 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); 1 release sentence in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (a Local redefinition); Proof
   using lines on 134 lemmas, 100 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's
   context the section variables that its list does not name, but not one that the goal depends on, nor a section Let
   whose hypotheses all stay; in 2 sentences besides the Local redefinitions, the name ARefill_iface.refill_ret written
   with a longer module path in front, as C8_1.ARefill_iface.refill_ret; in those modules, besides the Requires of
   ZArithSel, 204 Require, Import and Export sentences that the release texts do not have (73 Import sentences of
   modules of the merged ck/ files (for example Import C8_1.AProto); 69 release sentences with some of their names only;
   50 release sentences (whole, or with only some of their names) in which asan_ubsan_agrees_alloc_forced_only is
   written asan_agrees_alloc_forced_only; 4 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW; 5 Requires of
   lib/Symbols.v; 3 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require ARepFrame ARepKit)), in
   place of 61 of theirs; in the 11 modules made from release files, against the release texts, leaving out changes only
   of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols names; names
   written with a longer module path; module paths of asan_ubsan_agrees_alloc_forced_only written as paths of
   asan_agrees_alloc_forced_only; Proof using lines; pin_clear steps; Local redefinitions of tactics; and Section
   CANSEC, Context and End CANSEC lines): 45 new or changed proofs, in the modules F_aensure, F_apopulate, F_agetfrom
   and F_arefill; 35 new or changed lemma statements, in the modules F_aensure, F_apopulate, F_agetfrom and F_arefill; 3
   other new or changed sentences, in the module F_apopulate; besides the cited lines, the modules with cited lines copy
   word for word these lines of the same release files (each release line counted once): 62 lines of Require and Import
   sentences; 66 lines of Section, Variable, Variables, Hypothesis and End sentences; 4 lines of Let definitions; 11
   lines of Unset sentences; 11 lines of Open Scope sentences; and 101 lines of Ltac definitions and Ltac redefinitions;
   outside the cited lines, the modules with cited lines hold 18 release lines whose only change is white space (line
   breaks or indentation), 3 whose only change, apart from white space, is that numbers are written as Symbols names,
   and 46 whose only change, apart from white space, is that module paths of asan_ubsan_agrees_alloc_forced_only are
   written as paths of asan_agrees_alloc_forced_only (45 lines of Require sentences and 1 line of Ltac redefinitions).
   *)
(* Modified by Theorem Labs, 2026-12: 25 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic
   bodies as before; 11 of them are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the lemmas RK_img, RK_obj, RK_tlow, RK_thigh, RK_tstat, RK_rec
   and RK_slots name, for each written range, the one hypothesis that keeps it apart, with the tactics kpre_refill and
   kws of that file; the tactic kind starts with kpre_refill too, through the new tactic kpre, in place of its own first
   step. *)
(* Modified by Theorem Labs, 2026-12: the tactic kind proves each written range with lia_d1 of ck/CellLia.v in place of
   lia; a comment is added. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; a qualified name that could also
   mean another module has more of its path in front; lines that got too long are broken; 3 comments are reworded; 7
   comments are new. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_11.v, SHA-256
   b7956f08db2adee398853705204f9bcbb33a2bf9315352fbccd51db223c2fdd3 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ARepExt.v, SHA-256
   e0346ee39a2f5b977c0f3283ee2c4f463d6698839b3920d5a20eb07279a02a2e; items without data of ck/C8_11.v; names of files
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_11_facts.v,
   SHA-256 8ac7871e4efde8de40cc6a07e3ee9b0e65a4f4d57d138ed8d786fc01b25dfe72; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no address, word or byte of it, from C8_11 (ASecFrame,
   ASecFrame_2). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  Nodes LiaTuning RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  ABase
  BothRuntimeState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general C7_11_generalAndAcache4PShared_general KitCore_general.

Module ASecFrame.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude asan_agrees_alloc_forced_only.Lib.LiaTuning RegsEquivAnd2More.Frame Lib.Nodes
  AsanCtrl_data.AsanCtrl AsanCtrl BImg BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase
    BothW.ABase BothRuntimeState.ALayout
  BothRuntimeState.AHeapP RunConst STRW_memsetAndRunDraw.RunDraw.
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
  unfold BothRuntimeState_general2And3More.ABase_general.ABase.sclr, iclr, KLS, AIMG_LO, AIMG_HI in *.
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
  AsanEmbed BImg BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase BothW.ABase ATypes
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame
  BothRuntimeState_general.ALayout BothRuntimeState.ALayout BothRuntimeState.AHeapP RunConst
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
