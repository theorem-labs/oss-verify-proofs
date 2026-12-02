(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; LK_DICT at the 1.4 DICT arm
   (the need-dictionary return updates total_in), with the helper dict_need.  Edits marked [14]. *)
(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.Z5Dead3 — the arms of the slow machine keep the dead-field relation (pc-inflate,           ; Z1's 5b)

    Each [LK_X]: from two states in mode [X] related at [dead X], the arm answers alike and its run / leave / return
    states are related at their mode's mask ([DDm]).  Inline calls go through the [lkcalls] hints, so the arms are
    proved callee first.  The three loops (codelens_while, lenlens_while1 / 2) by induction, through [lkprims]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Local Open Scope Z_scope.

(** ** The ends of a block, and the trailer *)

Lemma LK_DONE : LK (EQDm DONE mALL) DDm DDm arm_DONE.
Proof. unfold arm_DONE. lk_unf. lk. Qed.
Global Hint Resolve LK_DONE : lkcalls.

Lemma LK_LENGTH : LK (EQDm LENGTH mALL) DDm DDm arm_LENGTH.
Proof. unfold arm_LENGTH. lk_unf. lk. Qed.
Global Hint Resolve LK_LENGTH : lkcalls.

Lemma LK_CHECK : LK (EQDm CHECK mALL) DDm DDm arm_CHECK.
Proof. unfold arm_CHECK. lk_unf. lk. Qed.
Global Hint Resolve LK_CHECK : lkcalls.

(** ** The decode chain *)

Lemma LK_LIT : LK (EQDm LIT mL) DDm DDm arm_LIT.
Proof. unfold arm_LIT. lk_unf. lk. Qed.
Global Hint Resolve LK_LIT : lkcalls.

Lemma LK_MATCH : LK (EQDm MATCH mLO) DDm DDm (arm_MATCH ivar_slow).
Proof. unfold arm_MATCH. lk_unf. lk. Qed.
Global Hint Resolve LK_MATCH : lkcalls.

Lemma LK_DISTEXT : LK (EQDm DISTEXT mNONE) DDm DDm (arm_DISTEXT ivar_slow).
Proof. unfold arm_DISTEXT. lk_unf. lk. Qed.
Global Hint Resolve LK_DISTEXT : lkcalls.

Lemma LK_DIST : LK (EQDm DIST mL) DDm DDm (arm_DIST ivar_slow).
Proof. unfold arm_DIST. lk_unf. lk. Qed.
Global Hint Resolve LK_DIST : lkcalls.

Lemma LK_LENEXT : LK (EQDm LENEXT mLE) DDm DDm (arm_LENEXT ivar_slow).
Proof. unfold arm_LENEXT. lk_unf. lk. Qed.
Global Hint Resolve LK_LENEXT : lkcalls.

Lemma LK_LEN : LK (EQDm LEN mALL) DDm DDm (arm_LEN ivar_slow).
Proof. unfold arm_LEN. lk_unf. lk. Qed.
Global Hint Resolve LK_LEN : lkcalls.

Lemma LK_LEN_ : LK (EQDm LEN_ mALL) DDm DDm (arm_LEN_ ivar_slow).
Proof. unfold arm_LEN_. lk_unf. lk. Qed.
Global Hint Resolve LK_LEN_ : lkcalls.

(** ** Stored blocks *)

Lemma LK_COPY : LK (EQDm COPY mL) DDm DDm arm_COPY.
Proof. unfold arm_COPY. lk_unf. lk. Qed.
Global Hint Resolve LK_COPY : lkcalls.

Lemma LK_COPY_ : LK (EQDm COPY_ mL) DDm DDm arm_COPY_.
Proof. unfold arm_COPY_. lk_unf. lk. Qed.
Global Hint Resolve LK_COPY_ : lkcalls.

Lemma LK_STORED : forall fl, LK (EQDm STORED mALL) DDm DDm (arm_STORED ivar_slow fl).
Proof. intros fl. unfold arm_STORED. lk_unf. lk. Qed.
Global Hint Resolve LK_STORED : lkcalls.

(** ** Dynamic tables *)

Notation RCL := (ROR (EQDm CODELENS mALL) (EQDm BAD mALL)).

Lemma LK_clbody_c : LK (EQDm CODELENS mALL) RCL DDm codelens_body.
Proof. unfold codelens_body. lk_unf. lk. Qed.
Lemma LK_clbody_b : LK (EQDm BAD mALL) RCL DDm codelens_body.
Proof. unfold codelens_body. lk_unf. lk. Qed.
Global Hint Resolve LK_clbody_c LK_clbody_b : lkprims.

Lemma LK_clwhile : forall k, LK RCL RCL DDm (codelens_while k).
Proof.
  induction k as [|k IH]; cbn [codelens_while].
  - apply LK_ret. tauto.
  - lk.
Qed.

Lemma LK_clwhile_c : forall k, LK (EQDm CODELENS mALL) RCL DDm (codelens_while k).
Proof.
  intros k. refine (LK_weak _ _ _ _ _ _ _ _ (fun _ _ E => E) (fun _ _ E => E) (LK_clwhile k)).
  intros w1 w2 E. left. exact E.
Qed.
Global Hint Resolve LK_clwhile_c : lkprims.

Lemma LK_CODELENS : forall fl, LK (EQDm CODELENS mALL) DDm DDm (arm_CODELENS ivar_slow fl).
Proof. intros fl. unfold arm_CODELENS. lk_unf. lk. Qed.
Global Hint Resolve LK_CODELENS : lkcalls.

Lemma LK_llw1 : forall k, LK (EQDm LENLENS mALL) (EQDm LENLENS mALL) DDm (lenlens_while1 k).
Proof. induction k as [|k IH]; cbn [lenlens_while1]; lk_unf; lk. Qed.
Lemma LK_llw2 : forall k, LK (EQDm LENLENS mALL) (EQDm LENLENS mALL) DDm (lenlens_while2 k).
Proof. induction k as [|k IH]; cbn [lenlens_while2]; lk_unf; lk. Qed.
Global Hint Resolve LK_llw1 LK_llw2 : lkprims.

Lemma LK_LENLENS : forall fl, LK (EQDm LENLENS mALL) DDm DDm (arm_LENLENS ivar_slow fl).
Proof. intros fl. unfold arm_LENLENS. lk_unf. lk. Qed.
Global Hint Resolve LK_LENLENS : lkcalls.

Lemma LK_TABLE : forall fl, LK (EQDm TABLE mALL) DDm DDm (arm_TABLE ivar_slow fl).
Proof. intros fl. unfold arm_TABLE. lk_unf. lk. Qed.
Global Hint Resolve LK_TABLE : lkcalls.

(** ** Block headers *)

Lemma LK_TYPEDO : forall fl, LK (EQDm TYPEDO mALL) DDm DDm (arm_TYPEDO ivar_slow fl).
Proof. intros fl. unfold arm_TYPEDO. lk_unf. lk. Qed.
(** arm_TYPE calls arm_TYPEDO in mode TYPE. *)
Lemma LK_TYPEDO_T : forall fl, LK (EQDm TYPE mALL) DDm DDm (arm_TYPEDO ivar_slow fl).
Proof. intros fl. unfold arm_TYPEDO. lk_unf. lk. Qed.
Global Hint Resolve LK_TYPEDO LK_TYPEDO_T : lkcalls.

Lemma LK_TYPE : forall fl, LK (EQDm TYPE mALL) DDm DDm (arm_TYPE ivar_slow fl).
Proof. intros fl. unfold arm_TYPE. lk_unf. lk. Qed.
Global Hint Resolve LK_TYPE : lkcalls.

(** ** The stops *)

Lemma LK_BAD : LK (EQDm BAD mALL) DDm DDm arm_BAD.
Proof. unfold arm_BAD. lk_unf. lk. Qed.
Lemma LK_MEM : LK (EQDm MEM mALL) DDm DDm arm_MEM.
Proof. unfold arm_MEM. lk_unf. lk. Qed.
Lemma LK_SYNC : forall X, LK (EQDm X (dead X)) DDm DDm arm_SYNC.
Proof.
  intros X. unfold arm_SYNC. apply LK_return. intros w1 w2 E. exact (EQDm_DD X (dead X) w1 w2 (dsD_idem (dead X)) E).
Qed.

(** ** The stream header *)

Lemma LK_HCRC : LK (EQDm HCRC mNONE) DDm DDm arm_HCRC.
Proof. unfold arm_HCRC. lk_unf. lk. Qed.
Global Hint Resolve LK_HCRC : lkcalls.

Lemma LK_name_like : forall X flag, LK (EQDm X mNONE) (EQDm X mNONE) DDm (name_like flag).
Proof. intros X flag. unfold name_like. lk_unf. lk. Qed.
Global Hint Resolve LK_name_like : lkprims.

Lemma LK_COMMENT : LK (EQDm COMMENT mNONE) DDm DDm arm_COMMENT.
Proof. unfold arm_COMMENT. lk_unf. lk. Qed.
Global Hint Resolve LK_COMMENT : lkcalls.

Lemma LK_NAME : LK (EQDm NAME mNONE) DDm DDm arm_NAME.
Proof. unfold arm_NAME. lk_unf. lk. Qed.
Global Hint Resolve LK_NAME : lkcalls.

Lemma LK_EXTRA : LK (EQDm EXTRA mNONE) DDm DDm arm_EXTRA.
Proof. unfold arm_EXTRA. lk_unf. lk. Qed.
Global Hint Resolve LK_EXTRA : lkcalls.

Lemma LK_EXLEN : LK (EQDm EXLEN mNONE) DDm DDm arm_EXLEN.
Proof. unfold arm_EXLEN. lk_unf. lk. Qed.
Global Hint Resolve LK_EXLEN : lkcalls.

Lemma LK_OS : LK (EQDm OS mNONE) DDm DDm arm_OS.
Proof. unfold arm_OS. lk_unf. lk. Qed.
Global Hint Resolve LK_OS : lkcalls.

Lemma LK_TIME : LK (EQDm TIME mNONE) DDm DDm arm_TIME.
Proof. unfold arm_TIME. lk_unf. lk. Qed.
Global Hint Resolve LK_TIME : lkcalls.

Lemma LK_FLAGS : LK (EQDm FLAGS mNONE) DDm DDm arm_FLAGS.
Proof. unfold arm_FLAGS. lk_unf. lk. Qed.
Global Hint Resolve LK_FLAGS : lkcalls.

Lemma LK_HEAD : LK (EQDm HEAD mNONE) DDm DDm (arm_HEAD ivar_slow).
Proof. unfold arm_HEAD. lk_unf. lk. Qed.

(* [14] zlib 1.4 DICT (inflate.c l.709-712): RESTORE, then total_in += in - avail_in from the RESTOREd avail_in, then
   Z_NEED_DICT.  The uc step reads avail_in, which the dead-field relation masks, so the three steps go as one
   amodify (dict_need), equal to them pointwise (Z5Dead2.LK_ext). *)
Definition dict_need (w : iw) : iw :=
  wset_c (RESTORE w) (icset_total_in (w_c (RESTORE w))
    (wrap64 (ic_total_in (w_c (RESTORE w)) + wrap32 (ir_in (w_r w) - ir_have (w_r w))))).

Lemma LK_DICT : forall fl, LK (EQDm DICT mNONE) DDm DDm (arm_DICT ivar_slow fl).
Proof.
  intros fl. unfold arm_DICT. lk_unf.
  apply LK_gsk_m; [intros ?s; reflexivity | intros s0; cbv beta iota zeta].
  destruct (is_havedict s0 =? 0).
  - refine (LK_ext _ _ _ _ (abind (amodify dict_need) (fun _ => @areturn unit Z_NEED_DICT)) _ _).
    { intros [s c r]. reflexivity. }
    eapply LK_bind.
    + apply LK_amodify_m; [| intros w; reflexivity].
      intros [s1 c1 r1] [s2 c2 r2] (Er & Ec & Es). cbn [w_s w_c w_r] in Er, Ec, Es. subst r2.
      split; [reflexivity|]. split; [| exact Es].
      destruct c1, c2. cbv [dcl] in Ec. cbn in Ec |- *. injection Ec; intros; subst. reflexivity.
    + intros _. lk.
  - lk.
Qed.
Global Hint Resolve LK_DICT : lkcalls.

Lemma LK_DICTID : forall fl, LK (EQDm DICTID mNONE) DDm DDm (arm_DICTID ivar_slow fl).
Proof. intros fl. unfold arm_DICTID. lk_unf. lk. Qed.

Global Hint Resolve LK_HEAD LK_BAD LK_MEM LK_DICTID : lkcalls.

(** ** One trip *)

Lemma LK_at : forall {A} X (m : AM A) w1 w2, LK (EQDm X (dead X)) DDm DDm m -> DDm w1 w2 ->
  is_mode (w_s w1) = X -> RR DDm DDm (m w1) (m w2).
Proof. intros A X m w1 w2 Hm E M. exact (Hm w1 w2 (DD_branch X w1 w2 E M)). Qed.

(** Two slow trips from states equal outside their mode's dead fields answer alike, at states again equal outside
    their modes' dead fields. *)
Theorem LK_dispatch : forall fl, LK DDm DDm DDm (dispatch ivar_slow fl).
Proof.
  intros fl w1 w2 E. unfold dispatch. rewrite !abind_run. cbn [gs]. cbv beta zeta.
  rewrite <- (EQD_mode _ _ _ E).
  repeat match goal with
  | |- RR _ _ ((if is_mode (w_s w1) =? ?X then _ else _) w1) _ =>
      let H := fresh "H" in destruct (is_mode (w_s w1) =? X) eqn:H; cbv beta iota;
      [ apply Z.eqb_eq in H; apply (LK_at X _ w1 w2); [lk_call | exact E | exact H] | ]
  end.
  exact (LK_SYNC _ w1 w2 (DD_branch _ w1 w2 E eq_refl)).
Qed.
