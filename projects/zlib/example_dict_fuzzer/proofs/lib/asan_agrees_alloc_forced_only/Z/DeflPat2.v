(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeLF RefDeflSafeI1 BoundFw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record PATG2 (s : deflate_state) : Prop := {
  pg2_mode : dmode s = 0 \/ dmode s = 3 \/ dmode s = 4;
  pg2_strat : ds_strategy s = 0 \/ ds_strategy s = 1;
  pg2_wrap : ds_wrap s = 1 \/ (ds_wrap s = -1 /\ ds_status s = FINISH_STATE);
  pg2_st : ds_status s = INIT_STATE \/ ds_status s = BUSY_STATE \/ ds_status s = FINISH_STATE }.

Lemma CF4_proj : forall a b, CF4 b = CF4 a ->
  ds_level b = ds_level a /\ ds_strategy b = ds_strategy a /\ ds_wrap b = ds_wrap a /\ ds_status b = ds_status a.
Proof. intros a b E. unfold CF4 in E. injection E as E1 E2 E3 E4. auto. Qed.

Lemma CF4_dmode : forall a b, CF4 b = CF4 a -> dmode b = dmode a.
Proof. intros a b E. destruct (CF4_proj a b E) as (E1 & E2 & _). unfold dmode. rewrite E1, E2. reflexivity. Qed.

Lemma CF_CF4 : forall a b, CF b = CF a -> CF4 b = CF4 a.
Proof. intros a b E. destruct (CF_fields a b E) as (E1 & E2 & E3 & E4 & _). unfold CF4. rewrite E1, E2, E3, E4. reflexivity. Qed.

Lemma PATG2_CF4 : forall a b, CF4 b = CF4 a -> PATG2 a -> PATG2 b.
Proof.
  intros a b E [P1 P2 P3 P4]. destruct (CF4_proj a b E) as (E1 & E2 & E3 & E4).
  constructor; rewrite ?(CF4_dmode a b E), ?E2, ?E3, ?E4; assumption.
Qed.

