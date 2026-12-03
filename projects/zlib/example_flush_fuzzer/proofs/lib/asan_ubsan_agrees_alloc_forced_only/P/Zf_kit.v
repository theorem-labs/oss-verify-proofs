(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Printf_pieces.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67 for the binaries of zlib/example_flush_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Exec ITree Nodes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad PrintfModel PrintfFormats Stdio.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Printf_mlib Printf_pieces.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Lemma dec_digits_nz : forall x, (1 <= x < 2^64)%Z -> dec_digits x <> [].
Proof.
  intros x Hx. destruct (Z_lt_le_dec x 10).
  - rewrite dec_digits_small by lia. discriminate.
  - rewrite dec_digits_step by lia. intros E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
Qed.
Lemma dec_digits_zlength : forall x, 0 <= zlength (dec_digits x) <= 20.
Proof. intros x. unfold zlength. pose proof (dec_digits_length x). lia. Qed.

Lemma lit_run_app : forall lit rest,
  Forall (fun c => c <> 0 /\ c <> 37) lit ->
  match rest with [] => True | c1 :: _ => c1 = 0 \/ c1 = 37 end ->
  lit_run (lit ++ rest) = lit.
Proof.
  induction lit as [|c lit IH]; intros rest HF HR; cbn.
  - destruct rest as [|c1 r]; [reflexivity|]. cbn. destruct HR as [-> | ->]; reflexivity.
  - apply Forall_cons_iff in HF. destruct HF as [[H0 H37] HF].
    replace ((c =? 0) || (c =? 37))%bool with false.
    2:{ symmetry. apply Bool.orb_false_intro; apply Z.eqb_neq; assumption. }
    f_equal. apply IH; assumption.
Qed.

Lemma ppl_lit_cons : forall fuel lit c1 s2 args cnt,
  lit <> [] -> Forall (fun c => c <> 0 /\ c <> 37) lit ->
  (c1 = 0 \/ (c1 = 37 /\ match s2 with [] => False | c2 :: _ => c2 <> 37 end)) ->
  zlength lit <= INT_MAX - cnt ->
  printf_pieces_loop (S fuel) (lit ++ c1 :: s2) args cnt
  = match printf_pieces_loop fuel (c1 :: s2) args (cnt + zlength lit) with
    | Some (ps, r) => Some (lit :: ps, r) | None => None end.
Proof.
  intros fuel lit c1 s2 args cnt NE HF HC HL.
  rewrite ppl_unfold. destruct lit as [|c0 lit']; [contradiction|]. cbn [app].
  pose proof HF as HF0. apply Forall_cons_iff in HF. destruct HF as [[H0 H37] HF].
  replace (c0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact H0).
  cbv zeta.
  change (c0 :: lit' ++ c1 :: s2) with ((c0 :: lit') ++ c1 :: s2).
  rewrite (lit_run_app (c0 :: lit') (c1 :: s2) HF0 ltac:(cbn; lia)).
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
  replace ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool with false.
  2:{ symmetry. destruct HC as [-> | [-> HS]]; [reflexivity|]. cbn [Z.eqb Pos.eqb andb]. destruct s2 as [|c2 ?]; [contradiction|]. apply Z.eqb_neq. exact HS. }
  replace (0 <? zlength (c0 :: lit')) with true by (symmetry; apply Z.ltb_lt; unfold zlength; cbn; lia).
  replace (INT_MAX - cnt <? zlength (c0 :: lit')) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.
Lemma tail_pieces_plain : forall cnt p body, 0 <= cnt -> 1 <= zlength body -> p <= zlength body -> cnt + zlength body <= INT_MAX ->
  tail_pieces cnt 0 0 p [] body = Some ([[]; body], cnt + zlength body).
Proof.
  intros cnt p body Hc Hb Hp HI. unfold tail_pieces. cbv zeta. change (zlength (@nil Z)) with 0.
  replace (Z.max p (zlength body)) with (zlength body) by lia.
  replace (INT_MAX - 0 <? zlength body) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (Z.max 0 (0 + zlength body)) with (zlength body) by lia.
  replace (INT_MAX - cnt <? zlength body) with false by (symmetry; apply Z.ltb_ge; lia).
  unfold pad_pieces.
  replace (zlength body <=? 0 + zlength body) with true by (symmetry; apply Z.leb_le; lia).
  rewrite Z.leb_refl. cbn [orb negb Z.land Z.lxor Z.lor Z.eqb Z.lnot ZERO_PAD LEFT_ADJ]. reflexivity.
Qed.
Lemma tail_pieces_zero1 : forall cnt, 0 <= cnt -> cnt + 1 <= INT_MAX ->
  tail_pieces cnt 0 0 1 [] [] = Some ([[]; [48]; []], cnt + 1).
Proof.
  intros cnt Hc HI. unfold tail_pieces. cbv zeta. change (zlength (@nil Z)) with 0.
  change (Z.max 1 0) with 1. change (Z.max 0 (0 + 1)) with 1.
  replace (INT_MAX - 0 <? 1) with false by reflexivity.
  replace (INT_MAX - cnt <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  unfold pad_pieces. cbn. reflexivity.
Qed.
