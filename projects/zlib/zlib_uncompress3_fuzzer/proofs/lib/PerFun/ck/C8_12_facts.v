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
   that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_12_facts.v,
   SHA-256 407dffcb8d960478d1f621cccdccc6733f723bff8b2334c1fc45e2410c14bab0; with the module paths of this target. *)
(* 2 modules: statements about the program's image that state no address, word or byte of it, from C8_12 (ASecStore,
   ASF_kit). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_IfaceHeap C8_11.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  ABase
  BothRuntimeState BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  RunConst
  StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanStatementsAndWalkKit_general
  BothRuntimeState_general2And3More C7_11_generalAndAcache4PShared_general C7_5_general C8_Iface_general
  KitCore_general.

Module ASecStore.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation stdpp.gmap LinuxProcessSemantics.LinuxProcessSem.BvBase
  LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics LinuxProcessSemantics.LinuxProcessSem.MemImageType
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl_data.AsanCtrl AsanCtrl
  AsanEmbed BImg BothW.ABase BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP
    AsanStatementsAndWalkKit_general.AMalloc_iface
  KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface ATypes C8_Iface.ABase C8_IfaceHeap.ASecFacts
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
  LinuxProcessSemantics.Riscv.Prelude AsanCtrl BImg C8_Iface_general.ABase
    BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep
  BothRuntimeState_general2And3More.BothRuntimeState_general2.AHeapP BothRuntimeState.AHeapP C8_Iface_general.AHeapP
    C8_Iface.AHeapP C7_11_generalAndAcache4PShared_general.C7_11_general.ASec
  C8_11.ASec RunConst.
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
