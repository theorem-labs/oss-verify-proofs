(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeLF RefDeflSafeI1 BoundFw.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Export DeflPat2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record PATD (s : deflate_state) : Prop := { pd_pat : PATG2 s ; pd_lv : ds_level s <> 0 }.

Lemma PATD_CF4 : forall a b, CF4 b = CF4 a -> PATD a -> PATD b.
Proof. intros a b E [P L]. destruct (CF4_proj a b E) as (E1 & _). split; [exact (PATG2_CF4 a b E P) | rewrite E1; exact L]. Qed.

Record PAT3 (s : deflate_state) : Prop := {
  p3_lv : ds_level s <> 0;
  p3_strat : 0 <= ds_strategy s <= 4;
  p3_wrap : ds_wrap s = 1 \/ (ds_wrap s = -1 /\ ds_status s = FINISH_STATE);
  p3_st : ds_status s = INIT_STATE \/ ds_status s = BUSY_STATE \/ ds_status s = FINISH_STATE }.

Lemma PAT3_CF4 : forall a b, CF4 b = CF4 a -> PAT3 a -> PAT3 b.
Proof.
  intros a b E [P1 P2 P3 P4]. destruct (CF4_proj a b E) as (E1 & E2 & E3 & E4).
  constructor; rewrite ?E1, ?E2, ?E3, ?E4; assumption.
Qed.
Lemma PAT3_CF : forall a b, CF b = CF a -> PAT3 a -> PAT3 b.
Proof. intros a b E P. exact (PAT3_CF4 a b (CF_CF4 a b E) P). Qed.
Lemma PAT3_slf : forall s v, PAT3 s -> PAT3 (set_last_flush s v).
Proof. intros s v [P1 P2 P3 P4]. constructor; assumption. Qed.
Lemma PAT3_set_strm : forall s c, PAT3 s -> PAT3 (set_strm s c).
Proof. intros s c [P1 P2 P3 P4]. constructor; assumption. Qed.
Lemma PAT3_err : forall s e, PAT3 s -> PAT3 (fst (err_return s e)).
Proof. intros s e P. rewrite err_return_fst. apply PAT3_set_strm. exact P. Qed.
Lemma PAT3_busy : forall s, PAT3 s -> ds_status s = INIT_STATE -> PAT3 (set_status s BUSY_STATE).
Proof.
  intros s [P1 P2 P3 P4] E.
  assert (W : ds_wrap s = 1) by (destruct P3 as [W|[_ F]]; [exact W | rewrite E in F; discriminate F]).
  constructor; try assumption. - left. exact W. - right. left. reflexivity.
Qed.
Lemma PAT3_finish : forall s, PAT3 s -> ds_status s <> FINISH_STATE -> PAT3 (set_status s FINISH_STATE).
Proof.
  intros s [P1 P2 P3 P4] N.
  assert (W : ds_wrap s = 1) by (destruct P3 as [W|[_ F]]; [exact W | contradiction]).
  constructor; try assumption. - left. exact W. - right. right. reflexivity.
Qed.
Lemma PAT3_wrapneg : forall s, PAT3 s -> ds_status s = FINISH_STATE -> PAT3 (set_wrap s (-1)).
Proof. intros s [P1 P2 P3 P4] F. constructor; try assumption. right. split; [reflexivity | exact F]. Qed.
Lemma PAT3_PF : forall a b, PF b = PF a -> PAT3 a -> PAT3 b.
Proof.
  intros a b E P.
  pose proof (PF_fields _ _ E) as ((_ & _ & _ & _ & El & Es) & (_ & _ & _ & _ & _ & _ & _ & Ew) & (Est & _) & _).
  apply (PAT3_CF4 a b); [| exact P]. unfold CF4. rewrite El, Es, Ew, Est. reflexivity.
Qed.

Lemma PAT3_cases : forall s, dwf s -> PAT3 s ->
  (dmode s = 1 /\ ds_strategy s = 2) \/ (dmode s = 2 /\ ds_strategy s = 3)
  \/ (dmode s = 3 /\ ds_strategy s <> 2 /\ ds_strategy s <> 3 /\ 1 <= ds_level s <= 3)
  \/ (dmode s = 4 /\ ds_strategy s <> 2 /\ ds_strategy s <> 3 /\ 4 <= ds_level s <= 9).
Proof.
  intros s D [L S _ _]. pose proof (df_level _ D) as RL. unfold dmode, Z_HUFFMAN_ONLY, Z_RLE.
  replace (ds_level s =? 0) with false by (symmetry; apply Z.eqb_neq; exact L).
  destruct (Z.eqb_spec (ds_strategy s) 2) as [E2|N2]; [left; split; [reflexivity | exact E2]|].
  destruct (Z.eqb_spec (ds_strategy s) 3) as [E3|N3]; [right; left; split; [reflexivity | exact E3]|].
  destruct (Z.leb_spec (ds_level s) 3) as [H|H]; [right; right; left | right; right; right]; (split; [reflexivity|]; split; [exact N2|]; split; [exact N3 | lia]).
Qed.
Lemma PAT3_level : forall s, dwf s -> PAT3 s -> 1 <= ds_level s <= 9.
Proof. intros s D [L _ _ _]. pose proof (df_level _ D). lia. Qed.
Lemma PAT3_strategy : forall s, PAT3 s -> 0 <= ds_strategy s <= 4.
Proof. intros s [_ P _ _]. exact P. Qed.
Lemma PAT3_wrap2 : forall s, PAT3 s -> ds_wrap s <> 2.
Proof. intros s [_ _ P _]. destruct P as [W|[W _]]; rewrite W; discriminate. Qed.

