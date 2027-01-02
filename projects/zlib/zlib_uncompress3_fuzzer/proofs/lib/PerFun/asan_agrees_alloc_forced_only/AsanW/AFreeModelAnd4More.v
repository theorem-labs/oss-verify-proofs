(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 8 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 16 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 1 section lemma; a
   duplicate tactic deleted (one copy is kept in asan_agrees_alloc_forced_only/Lib/Step.v); its tactic is_closed_lits is
   renamed is_closed_lits_ShadowTac, with a Local alias under its old name. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 15 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 1 Local redefinition of a tactic from Stdlib's Zify, so its
   proofs run the same tactic body as before. *)
(* Modified by Theorem Labs, 2026-12: the proof of class_ok_all gives the computed value to the kernel once, by a VM
   cast at Qed, instead of computing it twice. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it
   loads. *)
(* Modified by Theorem Labs, 2026-12: the names that the walks for any image use and that load no image, moved whole,
   with their sections, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABytes.v
   (rw_cells_app, take_cells, rw_split), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points
   first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear
   unused section variables on 1 section lemma; a duplicate tactic deleted (one copy is kept in
   asan_agrees_alloc_forced_only/Lib/Step.v). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AModelFacts.v, SHA-256
   b5ffc51a5722580b841dc14f7b051d4603cb1f1f494d1caf99e2819ced7c5e8c and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AFreeModel.v, SHA-256
   d54e84450ca6ed62ac2de1ca7823dd33c2e6c1e7d5d06ff9f13ced658fcec77a and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ShadowTac.v, SHA-256
   35098ba80b9257be4f0c2b6adcf42e9774064bf0d1c1cb853b1036b4e18c772d and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/APrimFacts.v, SHA-256
   1e70d28ccad1b254ff496bde6e24ebd9665fb3841b94e52aa70e6e1466746d30 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/KitCells.v, SHA-256
   d1abbe60dd108ce31217b38f78924be0f1898af8c54dc5041ee0b922a3a4c25c; 5 files joined in one, each a module with its old
   name; the target's name and the library's path; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AFreeModelAnd4More.v, SHA-256
   30bb863995e5485b1f20f64fe30320913aaf3eb88786a1b76def7a00b7f475f2; with the module paths of this target. *)
(* 5 modules, each named after the file that it was; other files name them AFreeModelAnd4More.<module>: AModelFacts,
   AFreeModel, ShadowTac, APrimFacts, KitCells. *)
From Stdlib Require ZArith.ZArith micromega.Lia Bool.Bool NArith.NArith Lists.List Sorting.Permutation.
From stdpp Require bitvector.definitions gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require STree AsanCtrl
  AsanCtrl_data.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals MemAnd3More Cells.

Module AModelFacts.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.bitvector.definitions.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import stdpp.gmap.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section CANSEC1. Context {rc : runConstT}.


Lemma rz_size_eq : forall n, rz_size n = 16 * 2 ^ rz_log n.
Proof using . ltac2:(PinC.pin_clear []). intros n. unfold rz_size. rewrite Z.shiftl_mul_pow2. reflexivity. unfold
  rz_log.
  repeat (destruct (_ <=? _)); lia. Qed.

Lemma rounded_size_eq : forall n, rounded_size n = (Z.max n 8 + 7) / 8 * 8.
Proof using . ltac2:(PinC.pin_clear []). intros n. unfold rounded_size, rup. f_equal. f_equal. lia. Qed.


Lemma land_align8 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551608 = x - x mod 8.
Proof using . ltac2:(PinC.pin_clear []).
  intros x Hx.
  replace 18446744073709551608 with (Z.ldiff (Z.ones 64) (Z.ones 3)) by reflexivity.
  replace (x - x mod 8) with (Z.shiftl (Z.shiftr x 3) 3).
  2:{ rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  rewrite <- Z.ldiff_ones_r by lia.
  apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, !Z.ldiff_spec, !Z.testbit_ones_nonneg by lia.
  destruct (Z.ltb_spec i 64) as [L|L]; cbn.
  - reflexivity.
  - destruct (Z.eq_dec x 0) as [->|NZ]. { rewrite Z.bits_0. reflexivity. }
    rewrite (Z.bits_above_log2 x i); [reflexivity| lia |].
    apply Z.lt_le_trans with 64; [|lia]. apply Z.log2_lt_pow2; lia.
Qed.

Lemma rounded_size_align : forall n, rounded_size n = Z.max n 8 + 7 - (Z.max n 8 + 7) mod 8.
Proof using . ltac2:(PinC.pin_clear []). intros n. rewrite rounded_size_eq. Z.div_mod_to_equations. lia. Qed.



Lemma a_next_put_cls : forall c r st, a_next (put_cls c r st) = a_next st.
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.
Lemma a_live_put_cls : forall c r st, a_live (put_cls c r st) = a_live st.
Proof using . ltac2:(PinC.pin_clear []). intros. reflexivity. Qed.

Lemma size_of_class_small : forall c, c <= 16 -> size_of_class c = 32 * c.
Proof using . ltac2:(PinC.pin_clear []). intros c Hc. unfold size_of_class. replace (c <=? 16) with true by (symmetry;
  apply Z.leb_le; lia). reflexivity. Qed.
End CANSEC1.
End AModelFacts.

Module AFreeModel.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Definition enq_app (st1 : astate) (ch : achunk) : option astate :=
  match rev (a_qloc st1) with
  | b :: rl => if b_count b =? Q_BATCH then None
               else Some (set_qloc (rev (mkABatch (b_count b + 1) (b_size b + chunk_size ch) (ch :: b_chunks b) :: rl))
                                   (a_qloc_bytes st1 + chunk_size ch) st1)
  | [] => None
  end.
Definition enq_new (st1 : astate) (ch : achunk) : astate :=
  let r := get_cls st1 K_BATCH_CLASS in
  let st2 := put_cls K_BATCH_CLASS (cls_set_count (c_count r - 1) r) st1 in
  set_qloc (a_qloc st2 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]]) (a_qloc_bytes st2 + chunk_size ch + Q_BATCH_BYTES) st2.
Definition st_enq (st1 : astate) (ch : achunk) : astate :=
  match enq_app st1 ch with Some s => s | None => enq_new st1 ch end.
Definition st_after (st2 : astate) : astate :=
  if Q_CACHE <? a_qloc_bytes st2
  then set_qglob (a_qglob st2 ++ a_qloc st2) (a_qglob_bytes st2 + a_qloc_bytes st2) (set_qloc [] 0 st2)
  else st2.

Lemma afree_fast_eq : forall st p ch,
  (a_live st) !! p = Some ch -> chunk_size ch <= Q_MAX ->
  let st1 := set_live (delete p (a_live st)) st in
  (enq_app st1 ch = None -> 0 < c_count (get_cls st1 K_BATCH_CLASS)) ->
  (Q_CACHE < a_qloc_bytes (st_enq st1 ch) -> a_qglob_bytes (st_enq st1 ch) + a_qloc_bytes (st_enq st1 ch) <= Q_MAX) ->
  afree st (Some p) = aret (st_after (st_enq st1 ch)).
Proof using . ltac2:(PinC.pin_clear [@st; @p; @ch; @st1]).
  intros st p ch LIVE SZ st1 CNT NOREC.
  assert (AFTER : forall st2, (Q_CACHE < a_qloc_bytes st2 -> a_qglob_bytes st2 + a_qloc_bytes st2 <= Q_MAX) ->
            (if Q_CACHE <? a_qloc_bytes st2 then drain st2 (fun st3 => aret st3) else aret st2) = @aret astate (st_after st2)).
  { intros st2 NR. unfold st_after, drain.
    destruct (Z.ltb_spec Q_CACHE (a_qloc_bytes st2)) as [LT|GE]; [|reflexivity].
    cbn [a_qglob_bytes set_qglob].
    destruct (Z.ltb_spec Q_MAX (a_qglob_bytes st2 + a_qloc_bytes st2)) as [LT2|GE2]; [exfalso; specialize (NR LT); lia| reflexivity]. }
  unfold afree. rewrite LIVE. fold st1.
  replace (chunk_size ch <=? Q_MAX) with true by (symmetry; apply Z.leb_le; exact SZ).
  unfold enqueue. unfold st_enq in *. unfold enq_app in *.
  destruct (rev (a_qloc st1)) as [|b rl] eqn:RV.
  - unfold cache_alloc. specialize (CNT eq_refl).
    replace (0 <? c_count (get_cls st1 K_BATCH_CLASS)) with true by (symmetry; apply Z.ltb_lt; exact CNT).
    cbn [negb]. unfold enq_new in *. apply AFTER. exact NOREC.
  - destruct (Z.eqb_spec (b_count b) Q_BATCH) as [FULL|NF].
    + unfold cache_alloc. specialize (CNT eq_refl).
      replace (0 <? c_count (get_cls st1 K_BATCH_CLASS)) with true by (symmetry; apply Z.ltb_lt; exact CNT).
      cbn [negb]. unfold enq_new in *. apply AFTER. exact NOREC.
    + apply AFTER. exact NOREC.
Qed.

Lemma enq_app_Some : forall st1 ch s, enq_app st1 ch = Some s ->
  exists l b, a_qloc st1 = l ++ [b] /\ b_count b <> Q_BATCH
    /\ s = set_qloc (l ++ [mkABatch (b_count b + 1) (b_size b + chunk_size ch) (ch :: b_chunks b)]) (a_qloc_bytes st1 + chunk_size ch) st1.
Proof using . ltac2:(PinC.pin_clear [@st1; @ch]).
  intros st1 ch s E. unfold enq_app in E.
  destruct (rev (a_qloc st1)) as [|b rl] eqn:RV; [discriminate|].
  destruct (Z.eqb_spec (b_count b) Q_BATCH) as [F|NF]; [discriminate|].
  injection E as <-. exists (rev rl), b.
  assert (Q : a_qloc st1 = rev rl ++ [b]) by (rewrite <- (rev_involutive (a_qloc st1)), RV; reflexivity).
  split; [exact Q|]. split; [exact NF|]. cbn [rev]. reflexivity.
Qed.


Section Fields.
Variables (st : astate) (p : aptr) (ch : achunk).
Let st1 := set_live (delete p (a_live st)) st.


Definition same_core (s s' : astate) : Prop :=
  a_live s' = a_live s /\ a_next s' = a_next s /\ a_cinit s' = a_cinit s
  /\ a_space_beg s' = a_space_beg s /\ a_ptr_array s' = a_ptr_array s /\ a_nres s' = a_nres s /\ a_nsec s' = a_nsec s
  /\ (forall c, c <> K_BATCH_CLASS -> get_cls s' c = get_cls s c)
  /\ c_mapped_user (get_cls s' K_BATCH_CLASS) = c_mapped_user (get_cls s K_BATCH_CLASS)
  /\ c_allocated_user (get_cls s' K_BATCH_CLASS) = c_allocated_user (get_cls s K_BATCH_CLASS)
  /\ c_num_freed (get_cls s' K_BATCH_CLASS) = c_num_freed (get_cls s K_BATCH_CLASS)
  /\ c_mapped_free_array (get_cls s' K_BATCH_CLASS) = c_mapped_free_array (get_cls s K_BATCH_CLASS).

Lemma same_core_refl : forall s, same_core s s.
Proof using . ltac2:(PinC.pin_clear []). intros s. repeat split; intros; reflexivity. Qed.

Lemma get_cls_put_eq : forall c r s, get_cls (put_cls c r s) c = r.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold get_cls, put_cls. cbn. rewrite lookup_insert_eq. reflexivity.
  Qed.
Lemma get_cls_put_ne : forall c c' r s, c' <> c -> get_cls (put_cls c r s) c' = get_cls s c'.
Proof using . ltac2:(PinC.pin_clear []). intros. unfold get_cls, put_cls. cbn. rewrite lookup_insert_ne by congruence.
  reflexivity. Qed.


Lemma get_cls_set_qloc : forall l b s c, get_cls (set_qloc l b s) c = get_cls s c. Proof using . ltac2:(PinC.pin_clear
  []). reflexivity. Qed.

Lemma enq_new_core : forall s1,
  same_core s1 (enq_new s1 ch) /\ a_qglob (enq_new s1 ch) = a_qglob s1 /\ a_qglob_bytes (enq_new s1 ch) = a_qglob_bytes s1
  /\ c_count (get_cls (enq_new s1 ch) K_BATCH_CLASS) = c_count (get_cls s1 K_BATCH_CLASS) - 1
  /\ a_qloc (enq_new s1 ch) = a_qloc s1 ++ [mkABatch 1 (chunk_size ch + Q_BATCH_BYTES) [ch]]
  /\ a_qloc_bytes (enq_new s1 ch) = a_qloc_bytes s1 + chunk_size ch + Q_BATCH_BYTES
  /\ a_cls (enq_new s1 ch) = <[ K_BATCH_CLASS := cls_set_count (c_count (get_cls s1 K_BATCH_CLASS) - 1) (get_cls s1 K_BATCH_CLASS) ]> (a_cls s1).
Proof using ch. ltac2:(PinC.pin_clear [@ch]).
  intros s1. unfold enq_new. cbv zeta. rewrite !get_cls_set_qloc, !get_cls_put_eq.
  split.
  { unfold same_core. rewrite !get_cls_set_qloc, !get_cls_put_eq. repeat split; try reflexivity.
    intros c NE. rewrite get_cls_set_qloc, get_cls_put_ne by exact NE. reflexivity. }
  repeat split; reflexivity.
Qed.

Lemma same_core_trans : forall s1 s2 s3, same_core s1 s2 -> same_core s2 s3 -> same_core s1 s3.
Proof using . ltac2:(PinC.pin_clear []).
  intros s1 s2 s3 (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  unfold same_core. rewrite B1, B2, B3, B4, B5, B6, B7, B9, B10, B11, B12.
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|].
  split; [intros c NE; rewrite (B8 c NE); exact (A8 c NE)|].
  split; [exact A9|]. split; [exact A10|]. split; [exact A11| exact A12].
Qed.

Lemma st_after_q : forall s2,
  (Q_CACHE < a_qloc_bytes s2 -> a_qloc (st_after s2) = [] /\ a_qloc_bytes (st_after s2) = 0
      /\ a_qglob (st_after s2) = a_qglob s2 ++ a_qloc s2 /\ a_qglob_bytes (st_after s2) = a_qglob_bytes s2 + a_qloc_bytes s2)
  /\ (a_qloc_bytes s2 <= Q_CACHE -> st_after s2 = s2).
Proof using . ltac2:(PinC.pin_clear []).
  intros s2. unfold st_after. split; intros H.
  - replace (Q_CACHE <? a_qloc_bytes s2) with true by (symmetry; apply Z.ltb_lt; exact H). repeat split; reflexivity.
  - replace (Q_CACHE <? a_qloc_bytes s2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma st_after_core : forall s2, same_core s2 (st_after s2) /\ a_cls (st_after s2) = a_cls s2.
Proof using . ltac2:(PinC.pin_clear []).
  intros s2. unfold st_after. destruct (Q_CACHE <? a_qloc_bytes s2); [| split; [apply same_core_refl| reflexivity]].
  split; [| reflexivity]. repeat split; intros; reflexivity.
Qed.
End Fields.

Definition qfilt (f : achunk -> bool) (s : astate) : list achunk :=
  List.filter f (flat_map b_chunks (a_qloc s ++ a_qglob s)).

Lemma flat_map_app_chunks : forall (l1 l2 : list abatch), flat_map b_chunks (l1 ++ l2) = flat_map b_chunks l1 ++ flat_map b_chunks l2.
Proof using . ltac2:(PinC.pin_clear []). intros. apply flat_map_app. Qed.

Lemma enq_app_qfilt : forall f s1 ch s, f ch = false -> enq_app s1 ch = Some s -> qfilt f s = qfilt f s1.
Proof using . ltac2:(PinC.pin_clear [@ch]).
  intros f s1 ch s Hf E. unfold enq_app in E.
  destruct (rev (a_qloc s1)) as [|b rl] eqn:RV; [discriminate|].
  destruct (b_count b =? Q_BATCH); [discriminate|]. injection E as <-.
  unfold qfilt. cbn [a_qloc a_qglob set_qloc].
  assert (QL : a_qloc s1 = rev rl ++ [b]) by (rewrite <- (rev_involutive (a_qloc s1)), RV; reflexivity).
  rewrite QL. cbn [rev]. rewrite !flat_map_app_chunks. cbn [flat_map b_chunks app]. rewrite !app_nil_r.
  rewrite !List.filter_app. cbn [List.filter]. rewrite Hf. reflexivity.
Qed.

Lemma enq_new_qfilt : forall f s1 ch, f ch = false -> qfilt f (enq_new s1 ch) = qfilt f s1.
Proof using . ltac2:(PinC.pin_clear [@ch]).
  intros f s1 ch Hf. unfold enq_new, qfilt. cbn [a_qloc a_qglob set_qloc put_cls].
  rewrite !flat_map_app_chunks. cbn [flat_map b_chunks app]. rewrite !List.filter_app. cbn [List.filter]. rewrite Hf. cbn [app]. rewrite app_nil_r. reflexivity.
Qed.

Lemma st_enq_qfilt : forall f s1 ch, f ch = false -> qfilt f (st_enq s1 ch) = qfilt f s1.
Proof using . ltac2:(PinC.pin_clear [@ch]).
  intros f s1 ch Hf. unfold st_enq. destruct (enq_app s1 ch) as [s|] eqn:E; [exact (enq_app_qfilt f s1 ch s Hf E)| exact (enq_new_qfilt f s1 ch Hf)].
Qed.

Lemma st_after_qfilt : forall f s2, Permutation (qfilt f (st_after s2)) (qfilt f s2).
Proof using . ltac2:(PinC.pin_clear []).
  intros f s2. unfold st_after, qfilt. destruct (Q_CACHE <? a_qloc_bytes s2); [| apply Permutation_refl].
  cbn [a_qloc a_qglob set_qglob set_qloc app]. rewrite !flat_map_app_chunks, !List.filter_app. apply Permutation_app_comm.
Qed.

Lemma st_after_enq_qfilt : forall f s1 ch, f ch = false -> Permutation (qfilt f (st_after (st_enq s1 ch))) (qfilt f s1).
Proof using . ltac2:(PinC.pin_clear [@ch]).
  intros f s1 ch Hf. rewrite <- (st_enq_qfilt f s1 ch Hf). apply st_after_qfilt.
Qed.
End CANSEC1.
End AFreeModel.

Module ShadowTac.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import StrFun.
Import Shadow.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac fold_lits :=
  repeat match goal with
  | |- context [Z.b2z (?a <? ?b)%Z] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a <? b)%Z) in change (Z.b2z (a <? b)%Z) with v
  | |- context [Z.b2z (?a =? ?b)%Z] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.b2z (a =? b)%Z) in change (Z.b2z (a =? b)%Z) with v
  | |- context [Z.add ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.add a b) in change (Z.add a b) with v
  | |- context [Z.lor ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.lor a b) in change (Z.lor a b) with v
  | |- context [Z.land ?a ?b] => is_Zlit a; is_Zlit b; let v := eval vm_compute in (Z.land a b) in change (Z.land a b) with v
  end.

Ltac zify_lts K :=
  unfold bv_lts in K; rewrite ?land7_mod in K;
  rewrite !signed_lit_small64 in K by (Z.div_mod_to_equations; lia);
  zify_bool K.

Ltac prr l := match goal with |- evtF _ _ _ (MS ?r _ ?pc _ _ ?mm _) => idtac "pc=" pc;
  let rec go l := lazymatch l with | nil => idtac | ?k :: ?l' => let v := reg_val k in idtac k "=" v; go l' end in go l end.

Ltac is_closed_lits_ShadowTac E :=
  lazymatch E with
  | Z.add ?a ?b => is_closed_lits_ShadowTac a; is_closed_lits_ShadowTac b
  | Z.sub ?a ?b => is_closed_lits_ShadowTac a; is_closed_lits_ShadowTac b
  | Z.of_nat ?k => idtac
  | _ => is_Zlit E
  end.
Local Ltac is_closed_lits E := is_closed_lits_ShadowTac E.

Ltac addr_eq_tac_fast :=
  lazymatch goal with
  | |- Z_to_bv 64 ?e = wa ?t =>
      tryif (is_closed_lits e; is_closed_lits t)
      then (unfold wa; f_equal; vm_compute; reflexivity)
      else (symmetry; first [ apply wa_of_Z_to_bv; lia | apply wa_of_var; lia | unfold wa; f_equal; lia ])
  | _ => symmetry; first [ apply wa_of_Z_to_bv; lia | apply wa_of_var; lia | unfold wa; f_equal; lia ]
  end.

Ltac acc_facts B := assert (B : True) by exact I.

Ltac solve_acc_shadow H :=
  lazymatch goal with
  | |- acc_in ?RNG (Z_to_bv 64 ?E, ?n) =>
      let nz := eval cbv in (Z.of_nat n) in
      lazymatch type of H with rng _ ?lo ?len =>
        apply (rng_acc_litZ' RNG lo len E n nz H (@eq_refl Z nz) (@eq_refl bool true));
        let B := fresh "B" in acc_facts B;
        rewrite ?shad_div in B |- *; unfold ASHOFF in B |- *;
        rewrite ?Z.shiftr_div_pow2 in B |- * by lia; change (2 ^ 3)%Z with 8%Z in B |- *;
        Z.div_mod_to_equations; lia
      end
  end.

Ltac acc_hint_shadow :=
  lazymatch goal with
  | |- acc_in _ (Z_to_bv 64 ?E, _) =>
      first [ assumption
            | is_closed_lits E; match goal with H : rng _ 65536 _ |- _ => solve_acc_with H end
            | lazymatch E with context [Z.shiftr _ 3] =>
                match goal with H : rng _ (shad _) _ |- _ => solve_acc_shadow H end
              end ]
  end.

Ltac small_offset k :=
  lazymatch k with
  | Z0 => idtac
  | Zpos ?p => let b := eval vm_compute in (Z.ltb k 65536) in lazymatch b with true => idtac end
  end.

Ltac solve_load_guarded :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] =>
    let E := addr_expr a in
    match goal with
    | H : rw_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff E A in
        small_offset k;
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (rw_cells_read_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity | addr_eq_tac])
        end
    | H : ro_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff E A in
        small_offset k;
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with ro_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (ro_cells_read_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity | addr_eq_tac])
        end
    | HR : ov_read_bytes segs m a n = Some ?bs |- _ =>
        rewrite HR
    | HR : ov_read_bytes segs m ?a' n = Some ?bs |- _ =>
        cbv delta [wa] in HR;
        first [ rewrite HR
              | replace (ov_read_bytes segs m a n) with (Some bs)
                  by (rewrite <- HR; f_equal; word_eq_tac) ]
    end
  end;
  load_post.

Ltac solve_store_guarded :=
  match goal with
  | |- context [store_ok ?segs ?m ?a ?n] =>
    rewrite ?store_bytes_8', ?store_bytes_4', ?store_bytes_2', ?store_bytes_1';
    let E := addr_expr a in
    match goal with
    | H : rw_cells segs m ?A ?cs0 |- _ =>
        let k := addr_diff E A in
        small_offset k;
        let kn := eval vm_compute in (Z.to_nat k) in
        split_for_access H segs m A cs0 kn n;
        let cs := lazymatch type of H with rw_cells _ _ _ ?cs => cs end in
        let c := eval_cell_at cs kn in
        lazymatch c with Some ?c0 =>
          rewrite (rw_cells_store_ok_at segs m A cs kn c0 n a H) by (first [cells_cbv; reflexivity | reflexivity | addr_eq_tac]);
          cbv beta iota;
          match goal with
          | |- context [write_to_mem m a ?bs] =>
              replace (write_to_mem m a bs) with (write_to_mem m (wa (A + Z.of_nat kn)) bs) by (f_equal; addr_eq_tac)
          end
        end
    | HS : store_ok segs m ?a' n = true |- _ =>
        cbv delta [wa] in HS;
        first [ rewrite HS
              | replace (store_ok segs m a n) with true
                  by (rewrite <- HS; f_equal; word_eq_tac);
                try replace (write_to_mem m a) with (write_to_mem m a')
                  by (f_equal; word_eq_tac) ];
        cbv beta iota
    end
  end.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Lemma aip_zero : forall a s, 0 <= a < 8 -> (s = 0 \/ (0 < s <= 7 /\ a < s)) ->
  Z.land (Z.b2z (0 <? s)) (Z.lxor (Z.b2z (Z.lxor a 9223372036854775808 <? Z.lxor s 9223372036854775808)) 1) = 0.
Proof using . ltac2:(PinC.pin_clear []).
  intros a s Ha [Hs|Hs].
  - subst s. reflexivity.
  - change 9223372036854775808 with (2^63). rewrite !zb_lxor_sign, !Z.mod_small by lia.
    replace (0 <? s) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (a + 2^63 <? s + 2^63) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
End CANSEC1.
End ShadowTac.

Module APrimFacts.
Import Stdlib.ZArith.ZArith Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Lists.List.
Import stdpp.bitvector.definitions.
Import AsanCtrl_data.AsanCtrl.
Import STree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl.
Import MachineStepsAndNumberGoals.ZBridge.
Import AFreeModelAnd4More.AModelFacts.
Import stdpp.gmap.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Fixpoint forallb_range (f : Z -> bool) (lo : Z) (n : nat) : bool :=
  match n with O => true | S k => if f lo then forallb_range f (lo + 1) k else false end.

Lemma forallb_range_spec : forall f n lo, forallb_range f lo n = true -> forall z, lo <= z < lo + Z.of_nat n -> f z = true.
Proof using . ltac2:(PinC.pin_clear []).
  intros f n. induction n as [|k IH]; intros lo H z Hz; [lia|].
  cbn [forallb_range] in H. destruct (f lo) eqn:E; [| discriminate].
  destruct (Z.eq_dec z lo) as [->|NE]; [exact E|]. apply (IH (lo + 1) H). lia.
Qed.

Lemma range_by_compute : forall (P : Z -> Prop) (f : Z -> bool) lo hi,
  (forall z, f z = true -> P z) -> forallb_range f lo (Z.to_nat (hi - lo + 1)) = true ->
  forall z, lo <= z <= hi -> P z.
Proof using . ltac2:(PinC.pin_clear []).
  intros P f lo hi Hf Hb z Hz. apply Hf. apply (forallb_range_spec f _ lo Hb). lia.
Qed.

Lemma rz_log_range : forall n, 0 <= rz_log n <= 7.
Proof using . ltac2:(PinC.pin_clear []). intros n. unfold rz_log. repeat (destruct (_ <=? _)); lia. Qed.

Lemma rz_size_cases : forall n,
  rz_size n = 16 \/ rz_size n = 32 \/ rz_size n = 64 \/ rz_size n = 128 \/ rz_size n = 256 \/ rz_size n = 512 \/ rz_size n = 1024 \/ rz_size n = 2048.
Proof using . ltac2:(PinC.pin_clear []).
  intros n. rewrite rz_size_eq. pose proof (rz_log_range n) as R.
  assert (E : rz_log n = 0 \/ rz_log n = 1 \/ rz_log n = 2 \/ rz_log n = 3 \/ rz_log n = 4 \/ rz_log n = 5 \/ rz_log n = 6 \/ rz_log n = 7) by lia.
  destruct E as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; cbn; lia.
Qed.

Lemma rz_size_range : forall n, 16 <= rz_size n <= 2048 /\ rz_size n mod 16 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros n. destruct (rz_size_cases n) as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite
  E; (split; [lia| reflexivity]). Qed.

Lemma rounded_facts : forall n, Z.max n 8 <= rounded_size n <= Z.max n 8 + 7 /\ rounded_size n mod 8 = 0.
Proof using . ltac2:(PinC.pin_clear []). intros n. rewrite rounded_size_eq. Z.div_mod_to_equations. nia. Qed.

Lemma prim_facts : forall n, 1 <= n -> is_primary n = true ->
  needed_size n = rounded_size n + rz_size n
  /\ 16 <= rz_size n <= 2048 /\ rz_size n = 16 * 2 ^ rz_log n /\ rz_size n mod 16 = 0 /\ 0 <= rz_log n <= 7
  /\ Z.max n 8 <= rounded_size n <= Z.max n 8 + 7 /\ rounded_size n mod 8 = 0
  /\ 24 <= needed_size n <= 65536.
Proof using . ltac2:(PinC.pin_clear []).
  intros n N PRIM. pose proof (rz_size_range n) as [R1 R2]. pose proof (rounded_facts n) as [Q1 Q2]. pose proof (rz_log_range n) as RL.
  unfold needed_size. rewrite PRIM. unfold is_primary, needed0, K_MAX_SIZE in PRIM. apply Z.leb_le in PRIM.
  unfold needed0. repeat split; try lia. apply rz_size_eq.
Qed.

Lemma sllw_rz_gen : forall n, bv_swrap 32 (Z.shiftl 16 ((rz_log n mod 18446744073709551616) mod 32)) = rz_size n.
Proof using . ltac2:(PinC.pin_clear []).
  intros n. pose proof (rz_log_range n) as RLR. pose proof (rz_size_eq n) as RZE. pose proof (rz_size_range n) as [RR _].
  rewrite !(Z.mod_small (rz_log n)) by lia. rewrite Z.shiftl_mul_pow2 by lia. rewrite RZE.
  apply bv_swrap_small. unfold bv_half_modulus, bv_modulus.
  replace (2 ^ Z.of_N (32 - 1)) with 2147483648 by reflexivity. lia.
Qed.

Lemma sllw_rz_gen2 : forall n, bv_swrap 32 (Z.shiftl 16 (rz_log n mod 32)) = rz_size n.
Proof using . ltac2:(PinC.pin_clear []).
  intros n. pose proof (rz_log_range n) as RLR. rewrite <- (sllw_rz_gen n).
  rewrite !(Z.mod_small (rz_log n)) by lia. reflexivity.
Qed.

Definition class_ok (s : Z) : bool :=
  let c := class_id s in let S := size_of_class c in
  (1 <=? c) && (c <=? 30) && (s <=? S) && (S <=? 65536) && (S mod 16 =? 0) && (16 <=? S)
  && (implb (s <=? 512) (c =? Z.shiftr (s + 31) 5)) && (implb (512 <? s) (17 <=? c)).

Lemma class_ok_all : forallb_range class_ok 1 (Z.to_nat (65536 - 1 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_cast_no_check (eq_refl true). Qed.

Lemma class_facts : forall s, 1 <= s <= 65536 ->
  let c := class_id s in let S := size_of_class c in
  1 <= c <= 30 /\ s <= S <= 65536 /\ S mod 16 = 0 /\ 16 <= S
  /\ (s <= 512 -> c = Z.shiftr (s + 31) 5) /\ (512 < s -> 17 <= c).
Proof using . ltac2:(PinC.pin_clear []).
  intros s Hs. cbv zeta.
  pose proof (range_by_compute (fun s => let c := class_id s in let S := size_of_class c in
              1 <= c <= 30 /\ s <= S <= 65536 /\ S mod 16 = 0 /\ 16 <= S /\ (s <= 512 -> c = Z.shiftr (s + 31) 5) /\ (512 < s -> 17 <= c))
              class_ok 1 65536) as R.
  apply R; [| exact class_ok_all | exact Hs].
  intros z Hz. unfold class_ok in Hz. cbv zeta.
  repeat (apply andb_prop in Hz; destruct Hz as [Hz ?H]).
  repeat match goal with H : implb _ _ = true |- _ => rewrite implb_true_iff in H end.
  repeat split; intros; lia.
Qed.

Definition cls_ok (c : Z) : bool :=
  let S := size_of_class c in (16 <=? S) && (S <=? 65536) && (S mod 16 =? 0) && (2 <=? max_cached c) && (max_cached c <=? 16)
  && (implb (17 <=? c) (S mod 256 =? 0)) && (implb (17 <=? c) (768 <=? S)).
Lemma cls_ok_all : forallb_range cls_ok 1 (Z.to_nat (30 - 1 + 1)) = true.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.

Lemma cls_facts : forall c, 1 <= c <= 30 ->
  16 <= size_of_class c <= 65536 /\ size_of_class c mod 16 = 0 /\ 2 <= max_cached c <= 16
  /\ (17 <= c -> size_of_class c mod 256 = 0 /\ 768 <= size_of_class c).
Proof using . ltac2:(PinC.pin_clear []).
  intros c Hc.
  pose proof (range_by_compute (fun c => 16 <= size_of_class c <= 65536 /\ size_of_class c mod 16 = 0 /\ 2 <= max_cached c <= 16
              /\ (17 <= c -> size_of_class c mod 256 = 0 /\ 768 <= size_of_class c)) cls_ok 1 30) as R.
  apply R; [| exact cls_ok_all | exact Hc].
  intros z Hz. unfold cls_ok in Hz. cbv zeta in Hz.
  repeat (apply andb_prop in Hz; destruct Hz as [Hz ?H]).
  repeat match goal with H : implb _ _ = true |- _ => rewrite implb_true_iff in H end.
  repeat split; intros; lia.
Qed.

Lemma prim_class_facts : forall n c, 1 <= n -> is_primary n = true -> class_id (needed_size n) = c ->
  1 <= c <= 30 /\ needed_size n <= size_of_class c <= 65536 /\ size_of_class c mod 16 = 0
  /\ (needed_size n <= 512 -> c = Z.shiftr (needed_size n + 31) 5 /\ size_of_class c = 32 * c)
  /\ 2 <= max_cached c <= 16.
Proof using . ltac2:(PinC.pin_clear []).
  intros n c N PRIM HC. pose proof (prim_facts n N PRIM) as (NS & RZR & _ & _ & _ & _ & _ & NR).
  pose proof (class_facts (needed_size n) ltac:(lia)) as CF. cbv zeta in CF. rewrite HC in CF.
  destruct CF as (C1 & C2 & C3 & C4 & C5 & C6).
  pose proof (cls_facts c C1) as (D1 & D2 & D3 & D4).
  split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [| exact D3].
  intros L. split; [exact (C5 L)|]. apply size_of_class_small. specialize (C5 L). rewrite C5.
  rewrite Z.shiftr_div_pow2 by lia. clear -L NR. Z.div_mod_to_equations. lia.
Qed.
End CANSEC1.
End APrimFacts.

Module KitCells.
(* module KitCells: the cell lemma and tactics of AsanW/ABytes.v that name no image (rw_cells_app and the
   tactics that split a cell list), so that a walk for any image loads them without the ASan image.
   ABytes.v Require Exports this module; KitCore.v Requires it. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MemAnd3More.Mem Cells MachineStepsAndNumberGoals.Step.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* From ABytes.v. *)
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Section CANSEC1.
Context {rc : runConstT}.
Lemma rw_cells_app : forall segs m A cs1 cs2,
  rw_cells segs m A (cs1 ++ cs2) <->
  rw_cells segs m A cs1 /\ rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof using . ltac2:(PinC.pin_clear []).
  intros segs m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i)%Z with (A + (Z.of_nat (cells_size cs1) + i))%Z by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption|] |].
    + split; [exact B1|]. rewrite L1. exact B2.
    + split; [lia|]. split; [lia|]. intros i Hi. destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
      * apply HW1. lia.
      * replace (A + i)%Z with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1)))%Z by lia. apply HW2.
        lia.
Qed.
End CANSEC1.
Ltac take_cells k cs :=
  lazymatch k with
  | O => constr:(@nil cell)
  | S ?k' => lazymatch cs with ?c :: ?rest => let p := take_cells k' rest in constr:(c :: p) end
  end.
Ltac rw_split H k H1 H2 :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let cs1 := take_cells k cs in let cs2 := drop_cells k cs in
    let sz := eval cbv in (Z.of_nat (cells_size cs1)) in
    change cs with (cs1 ++ cs2) in H; apply rw_cells_app in H; destruct H as [H1 H2];
    change (Z.of_nat (cells_size cs1)) with sz in H2;
    repeat match type of H2 with rw_cells _ _ (?X + ?a + ?b)%Z _ =>
      lazymatch a with Z0 => fail | Zpos _ => idtac | Zneg _ => idtac end;
      lazymatch b with Z0 => fail | Zpos _ => idtac | Zneg _ => idtac end;
      let c := eval vm_compute in (a + b)%Z in
      replace (X + a + b)%Z with (X + c)%Z in H2 by lia end
  end.
End KitCells.
