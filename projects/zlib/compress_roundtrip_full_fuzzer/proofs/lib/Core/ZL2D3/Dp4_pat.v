(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D3.Dp4_pat: the deflate-state pattern [PATG4w] at strategy 0..4 (row D3, the path invariant's pattern)

                            (           "pg_strat to 0..4").  Live Z/DeflPat2's [PATG2] (zlib stream, status
    INIT / BUSY / FINISH, strategy 0 or 1, block mode stored / fast / slow) with strategy 0..4 and every block mode
    (the mode field goes: [dmode] is 0..4 by its definition).  The lemmas are DeflPat2's, renamed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.BoundFw ubsan_halts.Z.DeflPat2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record PATG4w (s : deflate_state) : Prop := {
  pg4w_strat : 0 <= ds_strategy s <= 4;
  pg4w_wrap : ds_wrap s = 1 \/ (ds_wrap s = -1 /\ ds_status s = FINISH_STATE);
  pg4w_st : ds_status s = INIT_STATE \/ ds_status s = BUSY_STATE \/ ds_status s = FINISH_STATE }.

Lemma PATG4w_CF4 : forall a b, CF4 b = CF4 a -> PATG4w a -> PATG4w b.
Proof.
  intros a b E [P2 P3 P4]. destruct (CF4_proj a b E) as (E1 & E2 & E3 & E4).
  constructor; rewrite ?E2, ?E3, ?E4; assumption.
Qed.

Lemma PATG4w_CF : forall a b, CF b = CF a -> PATG4w a -> PATG4w b.
Proof. intros a b E P. exact (PATG4w_CF4 a b (CF_CF4 a b E) P). Qed.

Lemma PATG4w_slf : forall s v, PATG4w s -> PATG4w (set_last_flush s v).
Proof. intros s v [P2 P3 P4]. constructor; assumption. Qed.
Lemma PATG4w_set_strm : forall s c, PATG4w s -> PATG4w (set_strm s c).
Proof. intros s c [P2 P3 P4]. constructor; assumption. Qed.
Lemma PATG4w_err : forall s e, PATG4w s -> PATG4w (fst (err_return s e)).
Proof. intros s e P. rewrite err_return_fst. apply PATG4w_set_strm. exact P. Qed.
Lemma PATG4w_busy : forall s, PATG4w s -> ds_status s = INIT_STATE -> PATG4w (set_status s BUSY_STATE).
Proof.
  intros s [P2 P3 P4] E.
  assert (W : ds_wrap s = 1) by (destruct P3 as [W|[_ F]]; [exact W | rewrite E in F; discriminate F]).
  constructor; try assumption. - left. exact W. - right. left. reflexivity.
Qed.
Lemma PATG4w_finish : forall s, PATG4w s -> ds_status s <> FINISH_STATE -> PATG4w (set_status s FINISH_STATE).
Proof.
  intros s [P2 P3 P4] N.
  assert (W : ds_wrap s = 1) by (destruct P3 as [W|[_ F]]; [exact W | contradiction]).
  constructor; try assumption. - left. exact W. - right. right. reflexivity.
Qed.
Lemma PATG4w_wrapneg : forall s, PATG4w s -> ds_status s = FINISH_STATE -> PATG4w (set_wrap s (-1)).
Proof. intros s [P2 P3 P4] F. constructor; try assumption. right. split; [reflexivity | exact F]. Qed.

Lemma PATG4w_PF : forall a b, PF b = PF a -> PATG4w a -> PATG4w b.
Proof.
  intros a b E P.
  pose proof (PF_fields _ _ E) as ((_ & _ & _ & _ & El & Es) & (_ & _ & _ & _ & _ & _ & _ & Ew) & (Est & _) & _).
  apply (PATG4w_CF4 a b); [| exact P]. unfold CF4. rewrite El, Es, Ew, Est. reflexivity.
Qed.

Lemma PATG4w_level : forall s, dwf s -> PATG4w s -> 0 <= ds_level s <= 9.
Proof. intros s D _. exact (df_level _ D). Qed.

Lemma PATG4w_strategy : forall s, PATG4w s -> 0 <= ds_strategy s <= 4.
Proof. intros s P. exact (pg4w_strat _ P). Qed.

Lemma PATG4w_wrap2 : forall s, PATG4w s -> ds_wrap s <> 2.
Proof. intros s P. destruct (pg4w_wrap _ P) as [W|[W _]]; rewrite W; discriminate. Qed.

(** every PATG2 state is a PATG4w state (strategy 0 or 1 is in 0..4) *)
Lemma PATG4w_of_PATG2 : forall s, PATG2 s -> PATG4w s.
Proof. intros s P. constructor; [pose proof (PATG2_strategy s P); lia| exact (pg2_wrap _ P)| exact (pg2_st _ P)]. Qed.
