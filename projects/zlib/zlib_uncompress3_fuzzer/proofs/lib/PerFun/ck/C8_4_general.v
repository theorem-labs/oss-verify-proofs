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
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: items that other files hold now left out; loads and names of other files brought
   up to date; short names added. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_4_general.v,
   SHA-256 15cdcbef7cdca6b2bd7d6a3bbdf3badaf3c2fae767e62e807765968f2d02f517; with the module paths of this target. *)
(* 2 modules: definitions, lemmas and tactics that hold no data of the program, from C8_4 (F_afree_icpt, AFreeRead).
   *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From Ltac2 Require Ltac2.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  LiaTuning RunConst StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general C7_4_general2 C8_1_general C8_Iface_general KitCore_general.

Module F_afree_icpt.
Set Warnings "-require-in-module".
Import STRW_memsetAndRunDraw.RunDraw Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia
  Stdlib.Bool.Bool LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu BothRuntimeState_general2And3More.ABase_general.ABase KitCore_general.ABase
    RegsEquivAnd2More.Frame.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import C7_4_general2.F_afree_icpt.
Ltac band_leaf_with_general iclr AIMG_LO AIMG_HI ablk :=
  first [ leaf2
        | match goal with B : BothRuntimeState_general2And3More.ABase_general.ABase.sclr ?a _ |- context [?a] =>
            let B' := fresh "BB" in pose proof B as B'; unfold
              BothRuntimeState_general2And3More.ABase_general.ABase.sclr, KLS in B'; destruct B' as
              [B'|B']; leaf2 end
        | match goal with B : iclr ?a _ |- context [?a] =>
            let B' := fresh "BB" in pose proof B as B'; unfold iclr, AIMG_LO, AIMG_HI in B'; destruct B' as [_ [B'|B']]; leaf2 end
        | match goal with B : (ablk _) ?a _ |- context [?a] =>
            let B' := fresh "BB" in pose proof B as B'; unfold ablk, KLS, AIMG_HI in B'; destruct B' as [[? B']|[B' ?]]; leaf2 end
        | lia ].
Ltac band_disj_with_general iclr AIMG_LO AIMG_HI ablk := cbn [disjoint_from fst snd]; repeat match goal with |- _ /\ _
  => split end; first [exact I | band_leaf_with_general iclr AIMG_LO AIMG_HI ablk].
End F_afree_icpt.

Module AFreeRead.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning AsanCtrl AsanEmbed
    BothRuntimeState_general2And3More.ABase_general.ABase
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState_general.ARepQ C8_Iface_general.ARepQ
    C8_1_general.ARepQP
  BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame AFreeModelAnd4More.AFreeModel
    C8_1_general.AFreeRep C7_4_general2.F_afree_tail RunConst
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
Import ATypes C7_4_general2.AFreeRead.
Definition ek_of (L : alayout) (st : astate) (X : aconc) (Q : qconc) (n k24 : Z) (stj : word) (chunks : list word) : enq_kind :=
  let cnt24 := c_count (get_cls st K_BATCH_CLASS) in
  let maxc := Z_to_bv 64 (max_count st K_BATCH_CLASS) in
  let csz := Z_to_bv 64 (if a_cinit st then size_of_class K_BATCH_CLASS else 0) in
  let bl := List.last (a_qloc st) dummy_batch in
  let qz := List.last (q_loc Q) dummy_qb in
  let hs := map (Z_to_bv 64) (qhdrs L (b_chunks bl) (qb_ks qz)) in
  if enq_is_app st then EkAppend 0 (b_size bl) (b_count bl) hs cnt24 maxc csz stj
  else EkNew (match a_qloc st with [] => false | _ => true end) 0 (b_size bl) cnt24 maxc csz stj
             (Z_to_bv 64 (acompact K_BATCH_CLASS k24)) chunks (al_space_beg L) (abatch_addr L k24) hs.
Definition g_of (L : alayout) (st : astate) (Q : qconc) (delta : Z) : gqd :=
  mkGQ (Q_CACHE <? a_qloc_bytes st + delta) (match a_qglob st with [] => false | _ => true end)
       (Z.of_nat (length (a_qglob st))) (qfirst L (q_glob Q)) (qlast L (q_glob Q)) (a_qglob_bytes st) 0.
Definition fhm (L : alayout) (c k n : Z) : Z := aslot_addr L c k + rz_size n - 16.
Lemma st_enq_bytes : forall st p ch L X Q k24 stj chunks,
  let st1 := set_live (delete p (a_live st)) st in
  (enq_app st1 ch = None -> 0 < c_count (get_cls st K_BATCH_CLASS)) ->
  a_qloc_bytes (st_enq st1 ch) = a_qloc_bytes st + ek_delta (ek_of L st X Q (chunk_size ch) k24 stj chunks) (chunk_size ch)
  /\ a_qglob_bytes (st_enq st1 ch) = a_qglob_bytes st /\ a_qglob (st_enq st1 ch) = a_qglob st.
Proof using . ltac2:(PinC.pin_clear [@st; @p; @L; @X; @Q]).
  intros st p ch L X Q k24 stj chunks st1 CNT. unfold ek_of. cbv zeta.
  assert (EQ : enq_is_app st = enq_is_app st1) by reflexivity. rewrite EQ.
  unfold st_enq. destruct (enq_app st1 ch) as [s|] eqn:EA.
  - replace (enq_is_app st1) with true by (symmetry; apply (enq_is_app_spec st1 ch); eexists; exact EA). cbn [ek_delta].
    destruct (enq_app_Some st1 ch s EA) as (l & bl & QL & NF & ->). subst st1. cbn [a_qloc_bytes a_qglob_bytes a_qglob set_live set_qloc]. repeat split; reflexivity.
  - destruct (enq_is_app st1) eqn:E2; [exfalso; destruct (proj1 (enq_is_app_spec st1 ch) E2) as [s Hs]; congruence|]. cbn [ek_delta].
    pose proof (enq_new_core ch st1) as (_ & G1 & G2 & _ & _ & L2 & _). rewrite G1, G2, L2. subst st1. cbn [a_qloc_bytes a_qglob_bytes a_qglob set_live].
    unfold Q_BATCH_BYTES. repeat split; try reflexivity. lia.
Qed.
Lemma length_block_shadow_bytes : forall n, 0 <= n -> length (block_shadow_bytes n) = Z.to_nat (granules n).
Proof using . ltac2:(PinC.pin_clear [@n]).
  intros n Hn. unfold block_shadow_bytes. rewrite length_app, repeat_length, (granules_eq n Hn), shlen_floor.
  pose proof (shlen_nonneg n Hn). destruct (n mod 8 =? 0); cbn [length]; lia.
Qed.
Section Batches.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (Q : qconc).
Hypothesis WF : awf L st X.
Hypothesis CP : qcoupled L st X Q.
Local Abbreviation bslot_busy := (C7_4_general2.AFreeRead.bslot_busy L st X Q CP).
Lemma bslot_range : forall q, In q (q_loc Q ++ q_glob Q) -> 0 <= qb_slot q < ndist st K_BATCH_CLASS.
Proof using rc L st X Q WF CP. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @Q; @WF; @CP]).
  intros q Hq. destruct (bslot_busy q Hq) as (b & Hb & Sb & Cb & Kb).
  destruct WF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RANGE).
  apply RANGE. apply in_or_app. right. apply in_or_app. right. unfold busy_slots. rewrite <- Kb. apply in_map. apply List.filter_In.
  split; [exact Hb| rewrite Cb; apply Z.eqb_refl].
Qed.
End Batches.
Section Chunk.
Context {rc : runConstT}.
Variables (L : alayout) (st : astate) (X : aconc) (p : aptr) (c k n b1 ctx : Z) (l1 l2 : list xbusy).
Hypothesis WF : awf L st X.
Hypothesis XB : x_busy X = l1 ++ bfreed p c k n b1 ctx :: l2.
Lemma freed_range : 1 <= c < K_NUM_CLASSES /\ 0 <= k < ndist st c.
Proof using rc L st X p c k n b1 ctx l1 l2 WF XB. ltac2:(PinC.pin_clear [@rc; @L; @st; @X; @p; @c; @k; @n; @b1; @ctx;
  @l1; @l2; @WF; @XB]).
  pose proof (quar_class L st X p c k n b1 ctx l1 l2 XB WF) as HC. split; [exact HC|].
  destruct WF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC c HC) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RANGE).
  apply RANGE. apply in_or_app. right. apply in_or_app. right.
  rewrite (busy_slots_split X p c k n b1 ctx l1 l2 XB), Z.eqb_refl. apply in_or_app. right. left. reflexivity.
Qed.
End Chunk.
Section Variant.
Variables (L : alayout).
Lemma qfirst_cases : forall qs, qfirst L qs = 0 \/ exists q, In q qs /\ qfirst L qs = abatch_addr L (qb_slot q).
Proof using L. ltac2:(PinC.pin_clear [@L]). intros [|q qs]; [left; reflexivity| right; exists q; split; [left;
  reflexivity| reflexivity]]. Qed.
Lemma qlast_cases : forall qs, qlast L qs = 0 \/ exists q, In q qs /\ qlast L qs = abatch_addr L (qb_slot q).
Proof using L. ltac2:(PinC.pin_clear [@L]).
  intros qs. destruct qs as [|q0 qs0] eqn:E; [left; reflexivity| right]. rewrite <- E.
  assert (NE : qs <> []) by (subst; discriminate).
  exists (List.last qs dummy_qb). pose proof (app_removelast_last dummy_qb NE) as D. split.
  - rewrite D at 2. apply in_or_app. right. left. reflexivity.
  - rewrite D at 1. apply qlast_app1.
Qed.
End Variant.
End AFreeRead.
