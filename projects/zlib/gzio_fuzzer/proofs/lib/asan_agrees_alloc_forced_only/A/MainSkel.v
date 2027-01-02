(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bignum/proofs/lib/A/MainSkel.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 4 of its 51 lines of code are new or changed and 51 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/A/MainSkel.v of this fuzz target, with its module paths changed; 1 of its 51 lines of code is new or changed and 1 line of the source is left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Canon.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import RzCPS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition ct_shape (fs : Fs) (ct : ctrace) : TSet :=
  t_emit (evws (ct_chunks ct)) (t_exit (Z_to_bv 64 (ct_code ct)) fs).

Lemma is_prefix_app_single : forall {X} (l : list X) (x : X) tr,
  is_prefix tr (l ++ [x]) <-> is_prefix tr l \/ tr = l ++ [x].
Proof.
  intros X l x tr. split.
  - intros H. apply is_prefix_app_split in H as [H|(b' & -> & Hb)]; [left; exact H|].
    destruct b' as [|y b']; [left; rewrite app_nil_r; apply is_prefix_refl|].
    right. cbn in Hb. destruct Hb as [-> Hb]. apply is_prefix_nil_r in Hb. subst. reflexivity.
  - intros [H| ->]; [apply is_prefix_app_r; exact H| apply is_prefix_refl].
Qed.

Lemma ct_shape_iff : forall fs ct tr, ct_shape fs ct tr <-> is_prefix tr (ct_events fs ct).
Proof.
  intros fs ct tr. unfold ct_shape, ct_events. rewrite is_prefix_app_single.
  set (e := evws (ct_chunks ct)). set (x := ExitEv (Z_to_bv 64 (ct_code ct)) fs).
  change (t_emit e (t_emit [x] t_nil) tr <-> is_prefix tr e \/ tr = e ++ [x]).
  split.
  - intros [H|(tr' & E & H2)]; [left; exact H|]. subst tr.
    destruct H2 as [H3|(tr'' & E2 & H4)].
    + destruct tr' as [|y tr']; [left; rewrite app_nil_r; apply is_prefix_refl|].
      cbn in H3. destruct H3 as [-> H3]. apply is_prefix_nil_r in H3. subst. right. reflexivity.
    + unfold t_nil in H4. subst. right. rewrite app_nil_r. reflexivity.
  - intros [H| ->].
    + left. exact H.
    + right. exists [x]. split; [reflexivity|]. right. exists []. split; reflexivity.
Qed.






Section Skel.
Variable segs : list Segment.
Variable argv : list (list Z).
Variable fs : Fs.
Variables START OPEN FAILED OPENED : config -> Prop.
Variable EXIT : Z -> config -> Prop.

Hypothesis H_exit : forall code c, EXIT code c -> realizes segs c (t_exit (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) fs).
Hypothesis H_usage : Z.of_nat (length argv) <> 2 -> cpsE segs START (evw 2 (msg_usage (nth 0 argv []))) (EXIT 2).
Hypothesis H_to_open : Z.of_nat (length argv) = 2 -> cps segs START OPEN.
Hypothesis H_open_fail : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs = OCFail -> cps segs OPEN FAILED.
Hypothesis H_open : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs <> OCFail -> cps2 segs OPEN FAILED OPENED.
Hypothesis H_failed : Z.of_nat (length argv) = 2 -> cpsE segs FAILED (evw 2 (msg_cannot_open (nth 1 argv []))) (EXIT 2).
Hypothesis H_dir : Z.of_nat (length argv) = 2 -> open_class (nth 1 argv []) fs = OCDir -> cpsE segs OPENED (evw 2 (msg_read_error (nth 1 argv []))) (EXIT 2).
Hypothesis H_file : Z.of_nat (length argv) = 2 -> forall data, open_class (nth 1 argv []) fs = OCFile data ->
  cpsE segs OPENED (evws (ct_chunks (file_trace (map bv_unsigned data))))
                   (EXIT (ct_code (file_trace (map bv_unsigned data)))).



End Skel.
