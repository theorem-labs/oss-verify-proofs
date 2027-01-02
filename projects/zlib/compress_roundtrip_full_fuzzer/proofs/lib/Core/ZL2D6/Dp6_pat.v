(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Dp6_pat: the deflate-state pattern [PATG6] at strategy 0..4 and every wrapper (row D6)

                              [ZL2D3.Dp4_pat.PATG4w] (zlib only: wrap 1, or -1 after the trailer) widened to the
    three wrappers rt292's harness writes: raw (wrap 0), zlib (wrap 1) and gzip (wrap 2, live GzDA/Br_pat's PATG4),
    with -1 / -2 after the trailer.  Two coherence fields say which header state goes with which wrapper:
    INIT_STATE only at raw or zlib (deflateReset), GZIP_STATE only at gzip. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.BoundFw ubsan_halts.Z.DeflPat2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_pat.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record PATG6 (s : deflate_state) : Prop := {
  pg6_strat : 0 <= ds_strategy s <= 4;
  pg6_wrap : 0 <= ds_wrap s <= 2 \/ ((ds_wrap s = -1 \/ ds_wrap s = -2) /\ ds_status s = FINISH_STATE);
  pg6_st : ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE \/ ds_status s = BUSY_STATE \/ ds_status s = FINISH_STATE;
  pg6_init : ds_status s = INIT_STATE -> ds_wrap s = 0 \/ ds_wrap s = 1;
  pg6_gz : ds_status s = GZIP_STATE -> ds_wrap s = 2 }.

Lemma PATG6_CF4 : forall a b, CF4 b = CF4 a -> PATG6 a -> PATG6 b.
Proof.
  intros a b E [P2 P3 P4 P5 P6]. destruct (CF4_proj a b E) as (E1 & E2 & E3 & E4).
  constructor; rewrite ?E2, ?E3, ?E4; assumption.
Qed.

Lemma PATG6_CF : forall a b, CF b = CF a -> PATG6 a -> PATG6 b.
Proof. intros a b E P. exact (PATG6_CF4 a b (CF_CF4 a b E) P). Qed.

Lemma PATG6_slf : forall s v, PATG6 s -> PATG6 (set_last_flush s v).
Proof. intros s v [P2 P3 P4 P5 P6]. constructor; assumption. Qed.
Lemma PATG6_set_strm : forall s c, PATG6 s -> PATG6 (set_strm s c).
Proof. intros s c [P2 P3 P4 P5 P6]. constructor; assumption. Qed.
Lemma PATG6_err : forall s e, PATG6 s -> PATG6 (fst (err_return s e)).
Proof. intros s e P. rewrite err_return_fst. apply PATG6_set_strm. exact P. Qed.

(** before the trailer the wrapper is raw, zlib or gzip *)
Lemma PATG6_live : forall s, PATG6 s -> ds_status s <> FINISH_STATE -> 0 <= ds_wrap s <= 2.
Proof. intros s [P2 P3 P4 P5 P6] N. destruct P3 as [W|[_ F]]; [exact W| contradiction]. Qed.

Lemma PATG6_busy : forall s, PATG6 s -> ds_status s <> FINISH_STATE -> PATG6 (set_status s BUSY_STATE).
Proof.
  intros s P N. pose proof (PATG6_live s P N) as W. destruct P as [P2 P3 P4 P5 P6].
  constructor; cbn [ds_status ds_wrap ds_strategy set_status] in *; try assumption.
  - left. exact W.
  - right. right. left. reflexivity.
  - intros E. unfold BUSY_STATE, INIT_STATE in E. discriminate E.
  - intros E. unfold BUSY_STATE, GZIP_STATE in E. discriminate E.
Qed.

Lemma PATG6_finish : forall s, PATG6 s -> ds_status s <> FINISH_STATE -> PATG6 (set_status s FINISH_STATE).
Proof.
  intros s P N. pose proof (PATG6_live s P N) as W. destruct P as [P2 P3 P4 P5 P6].
  constructor; cbn [ds_status ds_wrap ds_strategy set_status] in *; try assumption.
  - left. exact W.
  - right. right. right. reflexivity.
  - intros E. unfold FINISH_STATE, INIT_STATE in E. discriminate E.
  - intros E. unfold FINISH_STATE, GZIP_STATE in E. discriminate E.
Qed.

(** after the trailer: wrap = -wrap (zlib 1 -> -1, gzip 2 -> -2) *)
Lemma PATG6_wrapneg : forall s, PATG6 s -> ds_status s = FINISH_STATE -> 0 < ds_wrap s -> PATG6 (set_wrap s (- ds_wrap s)).
Proof.
  intros s P F WP. pose proof P as [P2 P3 P4 P5 P6].
  assert (W : ds_wrap s = 1 \/ ds_wrap s = 2) by (destruct P3 as [W|[W _]]; lia).
  constructor; cbn [ds_status ds_wrap ds_strategy set_wrap] in *; try assumption.
  - right. split; [lia| exact F].
  - intros E. rewrite F in E. unfold FINISH_STATE, INIT_STATE in E. discriminate E.
  - intros E. rewrite F in E. unfold FINISH_STATE, GZIP_STATE in E. discriminate E.
Qed.

Lemma PATG6_PF : forall a b, PF b = PF a -> PATG6 a -> PATG6 b.
Proof.
  intros a b E P.
  pose proof (PF_fields _ _ E) as ((_ & _ & _ & _ & El & Es) & (_ & _ & _ & _ & _ & _ & _ & Ew) & (Est & _) & _).
  apply (PATG6_CF4 a b); [| exact P]. unfold CF4. rewrite El, Es, Ew, Est. reflexivity.
Qed.

Lemma PATG6_level : forall s, dwf s -> PATG6 s -> 0 <= ds_level s <= 9.
Proof. intros s D _. exact (df_level _ D). Qed.

Lemma PATG6_strategy : forall s, PATG6 s -> 0 <= ds_strategy s <= 4.
Proof. intros s P. exact (pg6_strat _ P). Qed.

(** every zlib-only state of row D3 / D4 is a PATG6 state *)
Lemma PATG6_of_PATG4w : forall s, PATG4w s -> PATG6 s.
Proof.
  intros s [P2 P3 P4]. constructor; [exact P2| | | |].
  - destruct P3 as [W|[W F]]; [left; lia| right; split; [left; exact W| exact F]].
  - destruct P4 as [E|[E|E]]; [left| right; right; left| right; right; right]; exact E.
  - intros E. destruct P3 as [W|[_ F]]; [right; exact W| rewrite F in E; unfold FINISH_STATE, INIT_STATE in E; discriminate E].
  - intros E. exfalso. destruct P4 as [E'|[E'|E']]; rewrite E in E'; unfold GZIP_STATE, INIT_STATE, BUSY_STATE, FINISH_STATE in E'; lia.
Qed.
