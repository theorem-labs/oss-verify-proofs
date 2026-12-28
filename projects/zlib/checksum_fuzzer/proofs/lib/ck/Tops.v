(* SPDX-License-Identifier: MIT *)
(** * ck/Tops: the 30 statements of checksum_fuzzer from the five walk statements

    The five walk statements are the Section hypotheses W1, W1u and W7
    (stated in [ck/Walks]), W5 ([ck/ARouteW]) and W6 ([ck/ARouteWB]).  W1u
    is the UBSan walk in tree form.
    From them those three files give the per-build facts ([OGen.side_ok] of
    each build at the budgets the statements read, and [accepts_all] of the
    classifier image), and each statement but one is one top of [ck/OTops]
    applied to those facts.
    [plain_halts_may_fail] is [PlainMF.plain_halts_may_fail_of_walk]
    applied to W1.
    [all_tops] is the conjunction of the 30.

    After [End Tops] each theorem takes the walk statements it uses as
    arguments, so [Check all_tops] shows which of the five it uses, and
    [Print Assumptions all_tops] lists its axioms.  This file runs neither:
    a Print Assumptions here is slow.  [ck/Inst] applies these theorems to the
    proved walk statements, and the Proof.v files cite [ck/Inst].

    No axiom, no parameter, no unfinished proof. *)
From Stdlib Require Import ZArith QArith List.
From OSSVerify.zlib.checksum_fuzzer Require Statements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require Import OTops Walks.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PlainMF ARouteW ARouteWB.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section Tops.

Hypothesis W1 : plain_walk_stmt.
Hypothesis W1u : ubsan_walk_stmt.
Hypothesis W5 : ARouteW.asan_walk_stmt.
Hypothesis W6 : ARouteWB.asan_ubsan_walk_stmt.
Hypothesis W7 : cls_walk_stmt.

(** ** Halting (8) *)

Theorem plain_halts_ok : Statements.plain_halts.
Proof using W1. ltac2:(PinC.pin_clear [@W1]). exact (plain_halts_holds (plain_fo_16g_of_walk W1)). Qed.
Theorem ubsan_halts_ok : Statements.ubsan_halts.
Proof using W1u. ltac2:(PinC.pin_clear [@W1u]). exact (ubsan_halts_holds (ubsan_fo_16g_of_walk W1u)). Qed.
Theorem asan_halts_ok : Statements.asan_halts.
Proof using W5. ltac2:(PinC.pin_clear [@W5]). exact (asan_halts_holds (ARouteW.asan_fo_16g_of_walk W5)). Qed.
Theorem asan_ubsan_halts_ok : Statements.asan_ubsan_halts.
Proof using W6. ltac2:(PinC.pin_clear [@W6]). exact (asan_ubsan_halts_holds (ARouteWB.asan_ubsan_fo_16g_of_walk W6)).
  Qed.
Theorem plain_halts_any_exit_ok : Statements.plain_halts_any_exit.
Proof using W1. ltac2:(PinC.pin_clear [@W1]). exact (plain_halts_any_exit_holds (plain_fo_16g_of_walk W1)). Qed.
Theorem ubsan_halts_any_exit_ok : Statements.ubsan_halts_any_exit.
Proof using W1u. ltac2:(PinC.pin_clear [@W1u]). exact (ubsan_halts_any_exit_holds (ubsan_fo_16g_of_walk W1u)). Qed.
Theorem asan_halts_any_exit_ok : Statements.asan_halts_any_exit.
Proof using W5. ltac2:(PinC.pin_clear [@W5]). exact (asan_halts_any_exit_holds (ARouteW.asan_fo_16g_of_walk W5)). Qed.
Theorem asan_ubsan_halts_any_exit_ok : Statements.asan_ubsan_halts_any_exit.
Proof using W6. ltac2:(PinC.pin_clear [@W6]). exact (asan_ubsan_halts_any_exit_holds (ARouteWB.asan_ubsan_fo_16g_of_walk
  W6)). Qed.

(** ** Halting whatever the environment refuses (1) *)

Theorem plain_halts_may_fail_ok : Statements.plain_halts_may_fail.
Proof using W1. ltac2:(PinC.pin_clear [@W1]). exact (PlainMF.plain_halts_may_fail_of_walk W1). Qed.

(** ** Agreement (3) *)

Theorem ubsan_agrees_alloc_forced_only_ok : Statements.ubsan_agrees_alloc_forced_only.
Proof using W1 W1u. ltac2:(PinC.pin_clear [@W1; @W1u]). exact (ubsan_agrees_alloc_forced_only_holds
  (plain_fo_16g_of_walk W1) (ubsan_fo_512g_of_walk W1u)). Qed.
Theorem asan_agrees_alloc_forced_only_ok : Statements.asan_agrees_alloc_forced_only.
Proof using W1 W5. ltac2:(PinC.pin_clear [@W1; @W5]). exact (asan_agrees_alloc_forced_only_holds (plain_fo_2g_of_walk
  W1) (ARouteW.asan_fo_512g_of_walk W5)). Qed.
Theorem asan_ubsan_agrees_alloc_forced_only_ok : Statements.asan_ubsan_agrees_alloc_forced_only.
Proof using W1 W6. ltac2:(PinC.pin_clear [@W1; @W6]). exact (asan_ubsan_agrees_alloc_forced_only_holds
  (plain_fo_2g_of_walk W1) (ARouteWB.asan_ubsan_fo_512g_of_walk W6)). Qed.

(** ** Classifier totality (6) *)

Theorem asan_ca_total_ok : Statements.asan_ca_total.
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (asan_ca_total_holds W7). Qed.
Theorem asan_cb_total_ok : Statements.asan_cb_total.
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (asan_cb_total_holds W7). Qed.
Theorem ubsan_ca_total_ok : Statements.ubsan_ca_total.
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (ubsan_ca_total_holds W7). Qed.
Theorem ubsan_cb_total_ok : Statements.ubsan_cb_total.
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (ubsan_cb_total_holds W7). Qed.
Theorem asan_ubsan_ca_total_ok : Statements.asan_ubsan_ca_total.
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (asan_ubsan_ca_total_holds W7). Qed.
Theorem asan_ubsan_cb_total_ok : Statements.asan_ubsan_cb_total.
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (asan_ubsan_cb_total_holds W7). Qed.

(** ** Classifier soundness (6) *)

Theorem asan_ca_sound_ok : Statements.asan_ca_sound.
Proof using W1 W5 W7. ltac2:(PinC.pin_clear [@W1; @W5; @W7]). exact (asan_ca_sound_holds (plain_fo_16g_of_walk W1)
  (ARouteW.asan_fo_512g_of_walk W5) W7). Qed.
Theorem ubsan_ca_sound_ok : Statements.ubsan_ca_sound.
Proof using W1 W1u W7. ltac2:(PinC.pin_clear [@W1; @W1u; @W7]). exact (ubsan_ca_sound_holds (plain_fo_16g_of_walk W1)
  (ubsan_fo_512g_of_walk W1u) W7). Qed.
Theorem asan_ubsan_ca_sound_ok : Statements.asan_ubsan_ca_sound.
Proof using W1 W6 W7. ltac2:(PinC.pin_clear [@W1; @W6; @W7]). exact (asan_ubsan_ca_sound_holds (plain_fo_16g_of_walk W1)
  (ARouteWB.asan_ubsan_fo_512g_of_walk W6) W7). Qed.
Theorem asan_cb_sound_ok : Statements.asan_cb_sound.
Proof using W1 W5 W7. ltac2:(PinC.pin_clear [@W1; @W5; @W7]). exact (asan_cb_sound_holds (plain_fo_16g_of_walk W1)
  (ARouteW.asan_fo_512g_of_walk W5) W7). Qed.
Theorem ubsan_cb_sound_ok : Statements.ubsan_cb_sound.
Proof using W1 W1u W7. ltac2:(PinC.pin_clear [@W1; @W1u; @W7]). exact (ubsan_cb_sound_holds (plain_fo_16g_of_walk W1)
  (ubsan_fo_512g_of_walk W1u) W7). Qed.
Theorem asan_ubsan_cb_sound_ok : Statements.asan_ubsan_cb_sound.
Proof using W1 W6 W7. ltac2:(PinC.pin_clear [@W1; @W6; @W7]). exact (asan_ubsan_cb_sound_holds (plain_fo_16g_of_walk W1)
  (ARouteWB.asan_ubsan_fo_512g_of_walk W6) W7). Qed.

(** ** Classifier bounds (6), at b = 0 *)

Theorem asan_bound_good_ok : Statements.asan_bound_good (0 # 1).
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (asan_bound_good_holds W7). Qed.
Theorem asan_bound_diff_ok : Statements.asan_bound_diff (0 # 1).
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (asan_bound_diff_holds W7). Qed.
Theorem ubsan_bound_good_ok : Statements.ubsan_bound_good (0 # 1).
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (ubsan_bound_good_holds W7). Qed.
Theorem ubsan_bound_diff_ok : Statements.ubsan_bound_diff (0 # 1).
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (ubsan_bound_diff_holds W7). Qed.
Theorem asan_ubsan_bound_good_ok : Statements.asan_ubsan_bound_good (0 # 1).
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (asan_ubsan_bound_good_holds W7). Qed.
Theorem asan_ubsan_bound_diff_ok : Statements.asan_ubsan_bound_diff (0 # 1).
Proof using W7. ltac2:(PinC.pin_clear [@W7]). exact (asan_ubsan_bound_diff_holds W7). Qed.

(** ** All 30 *)

Theorem all_tops :
  Statements.plain_halts /\ Statements.ubsan_halts /\
  Statements.asan_halts /\ Statements.asan_ubsan_halts /\
  Statements.plain_halts_any_exit /\ Statements.ubsan_halts_any_exit /\
  Statements.asan_halts_any_exit /\ Statements.asan_ubsan_halts_any_exit /\
  Statements.plain_halts_may_fail /\
  Statements.ubsan_agrees_alloc_forced_only /\
  Statements.asan_agrees_alloc_forced_only /\
  Statements.asan_ubsan_agrees_alloc_forced_only /\
  Statements.asan_ca_total /\ Statements.asan_cb_total /\
  Statements.ubsan_ca_total /\ Statements.ubsan_cb_total /\
  Statements.asan_ubsan_ca_total /\ Statements.asan_ubsan_cb_total /\
  Statements.asan_ca_sound /\ Statements.ubsan_ca_sound /\ Statements.asan_ubsan_ca_sound /\
  Statements.asan_cb_sound /\ Statements.ubsan_cb_sound /\ Statements.asan_ubsan_cb_sound /\
  Statements.asan_bound_good (0 # 1) /\ Statements.asan_bound_diff (0 # 1) /\
  Statements.ubsan_bound_good (0 # 1) /\ Statements.ubsan_bound_diff (0 # 1) /\
  Statements.asan_ubsan_bound_good (0 # 1) /\ Statements.asan_ubsan_bound_diff (0 # 1).
Proof using W1 W1u W5 W6 W7. ltac2:(PinC.pin_clear [@W1; @W1u; @W5; @W6; @W7]).
  exact (conj plain_halts_ok (conj ubsan_halts_ok (conj asan_halts_ok (conj asan_ubsan_halts_ok
    (conj plain_halts_any_exit_ok (conj ubsan_halts_any_exit_ok (conj asan_halts_any_exit_ok
    (conj asan_ubsan_halts_any_exit_ok (conj plain_halts_may_fail_ok
    (conj ubsan_agrees_alloc_forced_only_ok (conj asan_agrees_alloc_forced_only_ok
    (conj asan_ubsan_agrees_alloc_forced_only_ok
    (conj asan_ca_total_ok (conj asan_cb_total_ok (conj ubsan_ca_total_ok (conj ubsan_cb_total_ok
    (conj asan_ubsan_ca_total_ok (conj asan_ubsan_cb_total_ok
    (conj asan_ca_sound_ok (conj ubsan_ca_sound_ok (conj asan_ubsan_ca_sound_ok
    (conj asan_cb_sound_ok (conj ubsan_cb_sound_ok (conj asan_ubsan_cb_sound_ok
    (conj asan_bound_good_ok (conj asan_bound_diff_ok (conj ubsan_bound_good_ok
    (conj ubsan_bound_diff_ok (conj asan_ubsan_bound_good_ok asan_ubsan_bound_diff_ok))))))))))))))))))))))))))))).
Qed.

End Tops.
