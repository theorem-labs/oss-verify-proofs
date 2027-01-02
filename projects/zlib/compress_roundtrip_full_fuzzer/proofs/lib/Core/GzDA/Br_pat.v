(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.Br_pat: gzio's deflate-state pattern [PATG4] and the invariant [dinv] (re-exported by DA_PathBr)

    [PATG4] is submission 5's [DeflPat2.PATG2] for a gzip stream at any level and strategy: wrap 2 (or -2 once the
    trailer is out), status GZIP / BUSY / FINISH.  [dinv] adds the kit's [DD], the sizes deflateInit2_(level, 8, 31,
    8, strategy) gives and the stream's own fields in range.  The lemmas follow DeflPat2's. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeLF ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.BoundFw ubsan_halts.Z.DeflPat2.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Record PATG4 (s : deflate_state) : Prop := {
  pg4_wrap : ds_wrap s = 2 \/ (ds_wrap s = -2 /\ ds_status s = FINISH_STATE);
  pg4_st : ds_status s = GZIP_STATE \/ ds_status s = BUSY_STATE \/ ds_status s = FINISH_STATE }.

(** what a stream's deflate state keeps between gz-layer calls *)
Definition dinv (ds : deflate_state) : Prop :=
  DD ds /\ PATG4 ds /\ ds_w_size ds = 32768 /\ ds_hash_size ds = 32768 /\ ds_lit_bufsize ds = 16384
  /\ zstrm_okP (zstrm_of_cs (ds_strm ds)).

Lemma PATG4_CF4 : forall a b, CF4 b = CF4 a -> PATG4 a -> PATG4 b.
Proof.
  intros a b E [P1 P2]. destruct (CF4_proj a b E) as (_ & _ & E3 & E4).
  constructor; rewrite ?E3, ?E4; assumption.
Qed.

Lemma PATG4_CF : forall a b, CF b = CF a -> PATG4 a -> PATG4 b.
Proof. intros a b E P. exact (PATG4_CF4 a b (CF_CF4 a b E) P). Qed.

Lemma PATG4_slf : forall s v, PATG4 s -> PATG4 (set_last_flush s v).
Proof. intros s v [P1 P2]. constructor; assumption. Qed.
Lemma PATG4_set_strm : forall s c, PATG4 s -> PATG4 (set_strm s c).
Proof. intros s c [P1 P2]. constructor; assumption. Qed.
Lemma PATG4_err : forall s e, PATG4 s -> PATG4 (fst (err_return s e)).
Proof. intros s e P. rewrite err_return_fst. apply PATG4_set_strm. exact P. Qed.

Lemma PATG4_wrap_live : forall s, PATG4 s -> ds_status s <> FINISH_STATE -> ds_wrap s = 2.
Proof. intros s [P1 _] N. destruct P1 as [W|[_ F]]; [exact W | contradiction]. Qed.

Lemma PATG4_busy : forall s, PATG4 s -> ds_status s <> FINISH_STATE -> PATG4 (set_status s BUSY_STATE).
Proof. intros s P N. pose proof (PATG4_wrap_live s P N) as W. constructor; [left; exact W | right; left; reflexivity]. Qed.

Lemma PATG4_finish : forall s, PATG4 s -> ds_status s <> FINISH_STATE -> PATG4 (set_status s FINISH_STATE).
Proof. intros s P N. pose proof (PATG4_wrap_live s P N) as W. constructor; [left; exact W | right; right; reflexivity]. Qed.

Lemma PATG4_wrapneg : forall s, PATG4 s -> ds_status s = FINISH_STATE -> ds_wrap s = 2 -> PATG4 (set_wrap s (-2)).
Proof. intros s [P1 P2] F W. constructor; [right; split; [reflexivity | exact F] | exact P2]. Qed.

Lemma PATG4_PF : forall a b, PF b = PF a -> PATG4 a -> PATG4 b.
Proof.
  intros a b E P.
  pose proof (PF_fields _ _ E) as ((_ & _ & _ & _ & El & Es) & (_ & _ & _ & _ & _ & _ & _ & Ew) & (Est & _) & _).
  apply (PATG4_CF4 a b); [| exact P]. unfold CF4. rewrite El, Es, Ew, Est. reflexivity.
Qed.

Lemma PATG4_wrap2 : forall s, PATG4 s -> ds_wrap s = 2 \/ ds_wrap s = -2.
Proof. intros s [P1 _]. destruct P1 as [W|[W _]]; [left | right]; exact W. Qed.

Lemma PATG4_st : forall s, PATG4 s -> ds_status s = 57 \/ ds_status s = 113 \/ ds_status s = 666.
Proof. intros s [_ P2]. exact P2. Qed.
