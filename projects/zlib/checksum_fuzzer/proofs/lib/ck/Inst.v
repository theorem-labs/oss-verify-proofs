(* SPDX-License-Identifier: MIT *)
(** * ck/Inst: the 30 statements of checksum_fuzzer, proved

    Each theorem below is one top of [ck/Tops] applied to the walk statements it reads.  The proof of
    each walk statement:
    - W1 [PlainWalkToday.plain_walk_today];
    - W1u [UbsanWalk.ubsan_walk];
    - W5 [AsanWalkADRV.asan_walk_adrv];
    - W6 [AsanUbsanWalkADRV.asan_ubsan_walk_adrv];
    - W7 [ClsWalkToday.cls_walk_today].
    W1 is proved from the walks of asan_agrees_alloc_forced_only/Plain/ and W7 from those of
    ubsan_agrees_alloc_forced_only/ClsW/; W5 and W6 from the driver's walk (the PA* and PB* modules)
    and the model's safety (the PT* modules); W1u from the driver statements at the UBSan image and the
    UBSan harness in S0 form.  The Proof.v files cite these theorems.

    All 30 statements are here.

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import QArith.
From OSSVerify.zlib.checksum_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Tops PlainWalkToday UbsanWalk AsanWalkADRV AsanUbsanWalkADRV ClsWalkToday.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaFast.lia_fast).
Local Ltac ClsW.Lib.StoreFast.tlia ::= gdisp_t_core ltac:(idtac; ClsW.Lib.StoreFast.sf_unhide)
  ltac:(ClsW.Lib.StoreFast.tlia_body).
Local Ltac ClsW.Lib.StoreFast.lia3 ::= gdisp ltac:(ClsW.Lib.StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; ClsW.Lib.StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Module T := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.Tops.
Local Notation W1 := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.PlainWalkToday.plain_walk_today (only parsing).
Local Notation W1u := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.UbsanWalk.ubsan_walk (only parsing).
Local Notation W5 := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.AsanWalkADRV.asan_walk_adrv (only parsing).
Local Notation W6 := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.AsanUbsanWalkADRV.asan_ubsan_walk_adrv (only parsing).
Local Notation W7 := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck.ClsWalkToday.cls_walk_today (only parsing).

(** ** Halting (8) *)

Theorem plain_halts_holds : Statements.plain_halts.
Proof. exact (T.plain_halts_ok W1). Qed.
Theorem ubsan_halts_holds : Statements.ubsan_halts.
Proof. exact (T.ubsan_halts_ok W1u). Qed.
Theorem asan_halts_holds : Statements.asan_halts.
Proof. exact (T.asan_halts_ok W5). Qed.
Theorem asan_ubsan_halts_holds : Statements.asan_ubsan_halts.
Proof. exact (T.asan_ubsan_halts_ok W6). Qed.
Theorem plain_halts_any_exit_holds : Statements.plain_halts_any_exit.
Proof. exact (T.plain_halts_any_exit_ok W1). Qed.
Theorem ubsan_halts_any_exit_holds : Statements.ubsan_halts_any_exit.
Proof. exact (T.ubsan_halts_any_exit_ok W1u). Qed.
Theorem asan_halts_any_exit_holds : Statements.asan_halts_any_exit.
Proof. exact (T.asan_halts_any_exit_ok W5). Qed.
Theorem asan_ubsan_halts_any_exit_holds : Statements.asan_ubsan_halts_any_exit.
Proof. exact (T.asan_ubsan_halts_any_exit_ok W6). Qed.

(** ** Halting whatever the environment refuses (1) *)

Theorem plain_halts_may_fail_holds : Statements.plain_halts_may_fail.
Proof. exact (T.plain_halts_may_fail_ok W1). Qed.

(** ** Agreement (3) *)

Theorem ubsan_agrees_alloc_forced_only_holds : Statements.ubsan_agrees_alloc_forced_only.
Proof. exact (T.ubsan_agrees_alloc_forced_only_ok W1 W1u). Qed.
Theorem asan_agrees_alloc_forced_only_holds : Statements.asan_agrees_alloc_forced_only.
Proof. exact (T.asan_agrees_alloc_forced_only_ok W1 W5). Qed.
Theorem asan_ubsan_agrees_alloc_forced_only_holds : Statements.asan_ubsan_agrees_alloc_forced_only.
Proof. exact (T.asan_ubsan_agrees_alloc_forced_only_ok W1 W6). Qed.

(** ** Classifier totality (6) *)

Theorem asan_ca_total_holds : Statements.asan_ca_total.
Proof. exact (T.asan_ca_total_ok W7). Qed.
Theorem asan_cb_total_holds : Statements.asan_cb_total.
Proof. exact (T.asan_cb_total_ok W7). Qed.
Theorem ubsan_ca_total_holds : Statements.ubsan_ca_total.
Proof. exact (T.ubsan_ca_total_ok W7). Qed.
Theorem ubsan_cb_total_holds : Statements.ubsan_cb_total.
Proof. exact (T.ubsan_cb_total_ok W7). Qed.
Theorem asan_ubsan_ca_total_holds : Statements.asan_ubsan_ca_total.
Proof. exact (T.asan_ubsan_ca_total_ok W7). Qed.
Theorem asan_ubsan_cb_total_holds : Statements.asan_ubsan_cb_total.
Proof. exact (T.asan_ubsan_cb_total_ok W7). Qed.

(** ** Classifier soundness (6) *)

Theorem asan_ca_sound_holds : Statements.asan_ca_sound.
Proof. exact (T.asan_ca_sound_ok W1 W5 W7). Qed.
Theorem ubsan_ca_sound_holds : Statements.ubsan_ca_sound.
Proof. exact (T.ubsan_ca_sound_ok W1 W1u W7). Qed.
Theorem asan_ubsan_ca_sound_holds : Statements.asan_ubsan_ca_sound.
Proof. exact (T.asan_ubsan_ca_sound_ok W1 W6 W7). Qed.
Theorem asan_cb_sound_holds : Statements.asan_cb_sound.
Proof. exact (T.asan_cb_sound_ok W1 W5 W7). Qed.
Theorem ubsan_cb_sound_holds : Statements.ubsan_cb_sound.
Proof. exact (T.ubsan_cb_sound_ok W1 W1u W7). Qed.
Theorem asan_ubsan_cb_sound_holds : Statements.asan_ubsan_cb_sound.
Proof. exact (T.asan_ubsan_cb_sound_ok W1 W6 W7). Qed.

(** ** Classifier bounds (6), at b = 0 *)

Theorem asan_bound_good_holds : Statements.asan_bound_good (0 # 1).
Proof. exact (T.asan_bound_good_ok W7). Qed.
Theorem asan_bound_diff_holds : Statements.asan_bound_diff (0 # 1).
Proof. exact (T.asan_bound_diff_ok W7). Qed.
Theorem ubsan_bound_good_holds : Statements.ubsan_bound_good (0 # 1).
Proof. exact (T.ubsan_bound_good_ok W7). Qed.
Theorem ubsan_bound_diff_holds : Statements.ubsan_bound_diff (0 # 1).
Proof. exact (T.ubsan_bound_diff_ok W7). Qed.
Theorem asan_ubsan_bound_good_holds : Statements.asan_ubsan_bound_good (0 # 1).
Proof. exact (T.asan_ubsan_bound_good_ok W7). Qed.
Theorem asan_ubsan_bound_diff_holds : Statements.asan_ubsan_bound_diff (0 # 1).
Proof. exact (T.asan_ubsan_bound_diff_ok W7). Qed.
