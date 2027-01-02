(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bExit — a trip at Z_BLOCK / Z_TREES is the no-flush trip, or it leaves where the no-flush run goes on
      (pc-inflate,           ;        I4b, step 1b)

    [EXR iv a1 a2]: the flush trip's answer [a1] equals the no-flush trip's [a2], or [a1] leaves at a state [w'] at
    TYPE, LEN_ or COPY_ from which the no-flush run goes on exactly as [a2] does: [a2] is the no-flush trip FROM
    [w'] (the rest of the same trip: CODELENS's and STORED's ends, TYPE and DICT's chain into TYPE), or [a2] runs to
    [w'] itself (a fixed block's setup, whose no-flush trip ends there).
    [dispatch_fl_exit]: every trip at every flush is in [EXR] with the no-flush trip. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bFlush.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Definition EXR (iv : ivariant) (a1 a2 : ares unit) : Prop :=
  a1 = a2
  \/ (exists w', a1 = ALeave w'
                 /\ (is_mode (w_s w') = TYPE \/ is_mode (w_s w') = LEN_ \/ is_mode (w_s w') = COPY_)
                 /\ (a2 = dispatch iv Z_NO_FLUSH w' \/ a2 = ARun tt w')).

Lemma EXR_refl : forall iv a, EXR iv a a.
Proof. intros iv a. left. reflexivity. Qed.

Lemma EXR_bind : forall iv {A} (m : AM A) (k1 k2 : A -> AM unit) w,
  (forall x w1, m w = ARun x w1 -> EXR iv (k1 x w1) (k2 x w1)) -> EXR iv (abind m k1 w) (abind m k2 w).
Proof.
  intros iv A m k1 k2 w H. unfold abind. destruct (m w) as [x w1|w1|rc w1] eqn:E.
  - exact (H x w1 eq_refl).
  - apply EXR_refl.
  - apply EXR_refl.
Qed.

(** The no-flush trip from a state at mode m is m's arm (dispatch's selection, one line per mode). *)
Lemma dispatch_at : forall iv fl w m, is_mode (w_s w) = m ->
  dispatch iv fl w = (if m =? HEAD then arm_HEAD iv else if m =? FLAGS then arm_FLAGS
    else if m =? TIME then arm_TIME else if m =? OS then arm_OS else if m =? EXLEN then arm_EXLEN
    else if m =? EXTRA then arm_EXTRA else if m =? NAME then arm_NAME else if m =? COMMENT then arm_COMMENT
    else if m =? HCRC then arm_HCRC else if m =? DICTID then arm_DICTID iv fl else if m =? DICT then arm_DICT iv fl
    else if m =? TYPE then arm_TYPE iv fl else if m =? TYPEDO then arm_TYPEDO iv fl
    else if m =? STORED then arm_STORED iv fl else if m =? COPY_ then arm_COPY_ else if m =? COPY then arm_COPY
    else if m =? TABLE then arm_TABLE iv fl else if m =? LENLENS then arm_LENLENS iv fl
    else if m =? CODELENS then arm_CODELENS iv fl else if m =? LEN_ then arm_LEN_ iv
    else if m =? LEN then arm_LEN iv else if m =? LENEXT then arm_LENEXT iv else if m =? DIST then arm_DIST iv
    else if m =? DISTEXT then arm_DISTEXT iv else if m =? MATCH then arm_MATCH iv else if m =? LIT then arm_LIT
    else if m =? CHECK then arm_CHECK else if m =? LENGTH then arm_LENGTH else if m =? DONE then arm_DONE
    else if m =? BAD then arm_BAD else if m =? MEM then arm_MEM else arm_SYNC) w.
Proof. intros iv fl w m H. unfold dispatch, abind, gs. cbv beta. rewrite H. reflexivity. Qed.

Lemma dispatch_LEN_ : forall iv fl w, is_mode (w_s w) = LEN_ -> dispatch iv fl w = arm_LEN_ iv w.
Proof. intros iv fl w H. rewrite (dispatch_at iv fl w LEN_ H). reflexivity. Qed.

Lemma dispatch_COPY_ : forall iv fl w, is_mode (w_s w) = COPY_ -> dispatch iv fl w = arm_COPY_ w.
Proof. intros iv fl w H. rewrite (dispatch_at iv fl w COPY_ H). reflexivity. Qed.

Lemma dispatch_TYPE : forall iv fl w, is_mode (w_s w) = TYPE -> dispatch iv fl w = arm_TYPE iv fl w.
Proof. intros iv fl w H. rewrite (dispatch_at iv fl w TYPE H). reflexivity. Qed.

Lemma mode_set : forall m w, is_mode (w_s (wset_s w (iset_mode (w_s w) m))) = m.
Proof. intros m [s c r]. destruct s. reflexivity. Qed.

(** One step of the generic walk over two copies of an arm that differ only in the flush. *)
Ltac exr_go :=
  repeat first
    [ (lazymatch goal with |- EXR _ ?a ?a => apply EXR_refl end)
    | (lazymatch goal with |- EXR _ (abind _ _ _) (abind _ _ _) => apply EXR_bind; intros ? ? ? end)
    | (match goal with |- EXR _ ((if ?c then _ else _) _) ((if ?c then _ else _) _) => destruct c end)
    | (match goal with |- EXR _ (match ?e with (_, _) => _ end _) (match ?e with (_, _) => _ end _) =>
         destruct e end) ].

Section X.
  Variables (iv : ivariant) (fl : Z).

  Lemma codelens_exr : forall w, EXR iv (arm_CODELENS iv fl w) (arm_CODELENS iv Z_NO_FLUSH w).
  Proof.
    intros w. unfold arm_CODELENS. exr_go.
    all: destruct (iv_flush_exits iv && (fl =? Z_TREES)) eqn:Ex; [| change (Z_NO_FLUSH =? Z_TREES) with false;
           rewrite andb_false_r; apply EXR_refl].
    all: right; eexists; split; [reflexivity|].
    all: change (Z_NO_FLUSH =? Z_TREES) with false; rewrite andb_false_r.
    all: match goal with H : set_mode LEN_ ?w0 = ARun _ ?w1 |- _ =>
           unfold set_mode, us in H; injection H as _ Hw; subst w1;
           split; [right; left; apply mode_set|];
           left; symmetry; apply dispatch_LEN_; apply mode_set end.
  Qed.

  Lemma lenlens_exr : forall w, EXR iv (arm_LENLENS iv fl w) (arm_LENLENS iv Z_NO_FLUSH w).
  Proof. intros w. unfold arm_LENLENS. exr_go. all: apply codelens_exr. Qed.

  Lemma table_exr : forall w, EXR iv (arm_TABLE iv fl w) (arm_TABLE iv Z_NO_FLUSH w).
  Proof. intros w. unfold arm_TABLE. exr_go. all: apply lenlens_exr. Qed.

  Lemma stored_exr : forall w, EXR iv (arm_STORED iv fl w) (arm_STORED iv Z_NO_FLUSH w).
  Proof.
    intros w. unfold arm_STORED. exr_go.
    all: destruct (iv_flush_exits iv && (fl =? Z_TREES)) eqn:Ex; [| change (Z_NO_FLUSH =? Z_TREES) with false;
           rewrite andb_false_r; apply EXR_refl].
    all: right; eexists; split; [reflexivity|].
    all: change (Z_NO_FLUSH =? Z_TREES) with false; rewrite andb_false_r.
    all: match goal with H : set_mode COPY_ ?w0 = ARun _ ?w1 |- _ =>
           unfold set_mode, us in H; injection H as _ Hw; subst w1;
           split; [right; right; apply mode_set|];
           left; symmetry; apply dispatch_COPY_; apply mode_set end.
  Qed.

  (** A fixed block's setup at Z_TREES leaves at the state the no-flush trip ends in. *)
  Lemma typedo_exr : forall w, EXR iv (arm_TYPEDO iv fl w) (arm_TYPEDO iv Z_NO_FLUSH w).
  Proof.
    intros w. unfold arm_TYPEDO. change (Z_NO_FLUSH =? Z_TREES) with false. rewrite andb_false_r.
    destruct (iv_flush_exits iv && (fl =? Z_TREES)) eqn:Ex; [| apply EXR_refl].
    apply EXR_bind. intros s w1 E1.
    destruct (negb (is_last s =? 0)); [apply EXR_refl|].
    apply EXR_bind. intros [] w2 E2.
    apply EXR_bind. intros v w3 E3.
    apply EXR_bind. intros [] w4 E4.
    apply EXR_bind. intros [] w5 E5.
    apply EXR_bind. intros t w6 E6.
    destruct (t =? 0); [apply EXR_refl|].
    destruct (t =? 1); [| apply EXR_refl].
    unfold abind, us, set_mode, aleave, aret. cbv beta iota.
    right. eexists. split; [reflexivity|].
    split; [right; left; apply mode_set|]. right. reflexivity.
  Qed.

  Lemma type_exr : forall w, is_mode (w_s w) = TYPE -> EXR iv (arm_TYPE iv fl w) (arm_TYPE iv Z_NO_FLUSH w).
  Proof.
    intros w Hm. unfold arm_TYPE at 2. change ((Z_NO_FLUSH =? Z_BLOCK) || (Z_NO_FLUSH =? Z_TREES)) with false.
    rewrite andb_false_r.
    unfold arm_TYPE. destruct (iv_flush_exits iv && ((fl =? Z_BLOCK) || (fl =? Z_TREES))) eqn:Ex.
    - right. exists w. split; [reflexivity|]. split; [left; exact Hm|]. left.
      rewrite (dispatch_TYPE iv Z_NO_FLUSH w Hm). unfold arm_TYPE.
      change ((Z_NO_FLUSH =? Z_BLOCK) || (Z_NO_FLUSH =? Z_TREES)) with false. rewrite andb_false_r. reflexivity.
    - apply typedo_exr.
  Qed.

  Lemma dict_exr : forall w, EXR iv (arm_DICT iv fl w) (arm_DICT iv Z_NO_FLUSH w).
  Proof.
    intros w. unfold arm_DICT. exr_go.
    all: match goal with H : set_mode TYPE ?w0 = ARun _ ?w1 |- _ =>
           apply type_exr; unfold set_mode, us in H; injection H as _ Hw; subst w1; apply mode_set end.
  Qed.

  Lemma dictid_exr : forall w, EXR iv (arm_DICTID iv fl w) (arm_DICTID iv Z_NO_FLUSH w).
  Proof. intros w. unfold arm_DICTID. exr_go. all: apply dict_exr. Qed.

  (** Every trip at every flush is the no-flush trip, or leaves where the no-flush run goes on. *)
  Theorem dispatch_fl_exit : forall w, EXR iv (dispatch iv fl w) (dispatch iv Z_NO_FLUSH w).
  Proof.
    intros w. unfold dispatch. apply EXR_bind. intros s w1 E1.
    unfold gs in E1. injection E1 as <- <-.
    repeat match goal with
           | |- EXR _ ((if ?c then _ else _) _) ((if ?c then _ else _) _) => destruct c eqn:?
           end.
    (* by the arm's name, so that no lemma is tried against another arm (a failed unification unfolds both) *)
    all: lazymatch goal with
         | |- EXR _ (arm_TABLE _ _ _) _ => apply table_exr
         | |- EXR _ (arm_LENLENS _ _ _) _ => apply lenlens_exr
         | |- EXR _ (arm_CODELENS _ _ _) _ => apply codelens_exr
         | |- EXR _ (arm_STORED _ _ _) _ => apply stored_exr
         | |- EXR _ (arm_TYPEDO _ _ _) _ => apply typedo_exr
         | |- EXR _ (arm_DICT _ _ _) _ => apply dict_exr
         | |- EXR _ (arm_DICTID _ _ _) _ => apply dictid_exr
         | |- EXR _ (arm_TYPE _ _ _) _ => apply type_exr; apply Z.eqb_eq; assumption
         | |- EXR _ ?a ?a => apply EXR_refl
         end.
  Qed.
End X.
