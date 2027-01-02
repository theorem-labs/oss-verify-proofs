(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bFinW — after CHECK, the window does not matter (pc-inflate,           ;        I4b, FINISH)

    A call at Z_FINISH differs from the same call at Z_NO_FLUSH in two places only, both in its exit: Z_OK becomes
    Z_BUF_ERROR, and at mode CHECK or later with no window yet, the window is not allocated. From then on the two
    sessions' states differ in the five window fields only. Here:
    - [EQW]: two trip states equal outside the window fields (wsize, whave, wnext, window, window_blk);
    - [OB m]: [m] neither reads nor writes the window fields (run on a state with other window fields, it answers
      the same at a state with those window fields), with rules for every primitive the post-CHECK arms use;
    - [OB_CHECK] .. [OB_SYNC], and [dispatch_post]: a trip from mode CHECK, LENGTH, DONE or BAD answers alike from
      two EQW states (any machine, any flush). NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** The window fields *)

Record winv : Type := mkWin { wv_size : Z; wv_have : Z; wv_next : Z; wv_win : arr; wv_blk : option blk }.

Definition winof (s : inflate_state) : winv :=
  mkWin (is_wsize s) (is_whave s) (is_wnext s) (is_window s) (is_window_blk s).

Definition swin (s : inflate_state) (W : winv) : inflate_state :=
  iset_window_blk (iset_window (iset_wnext (iset_whave (iset_wsize s (wv_size W)) (wv_have W)) (wv_next W)) (wv_win W))
    (wv_blk W).

Definition wwin (w : iw) (W : winv) : iw := wset_s w (swin (w_s w) W).

(** [t] is [s] with [t]'s window fields. *)
Definition WD (s t : inflate_state) : Prop := swin s (winof t) = t.

Definition EQW (w1 w2 : iw) : Prop := w_c w1 = w_c w2 /\ w_r w1 = w_r w2 /\ WD (w_s w1) (w_s w2).

Lemma EQW_wwin : forall w W, EQW w (wwin w W).
Proof. intros w W. split; [reflexivity|]. split; [reflexivity|]. unfold WD. reflexivity. Qed.

Lemma EQW_to_wwin : forall w1 w2, EQW w1 w2 -> w2 = wwin w1 (winof (w_s w2)).
Proof.
  intros [s1 c1 r1] [s2 c2 r2] (Hc & Hr & Hw). cbn [w_s w_c w_r] in *. subst c2 r2.
  unfold wwin. cbn [wset_s w_s]. rewrite Hw. reflexivity.
Qed.

Lemma WD_refl : forall s, WD s s.
Proof. intros []. reflexivity. Qed.

Lemma EQW_refl : forall w, EQW w w.
Proof. intros w. split; [reflexivity|]. split; [reflexivity | apply WD_refl]. Qed.

(** every field but the window's is kept *)
Ltac wd_field := intros s t H; rewrite <- H; reflexivity.
Lemma WD_mode : forall s t, WD s t -> is_mode t = is_mode s. Proof. wd_field. Qed.
Lemma WD_wrap : forall s t, WD s t -> is_wrap t = is_wrap s. Proof. wd_field. Qed.
Lemma WD_flags : forall s t, WD s t -> is_flags t = is_flags s. Proof. wd_field. Qed.
Lemma WD_wbits : forall s t, WD s t -> is_wbits t = is_wbits s. Proof. wd_field. Qed.
Lemma WD_check : forall s t, WD s t -> is_check t = is_check s. Proof. wd_field. Qed.
Lemma WD_total : forall s t, WD s t -> is_total t = is_total s. Proof. wd_field. Qed.

Definition rmapw {A} (W : winv) (r : ares A) : ares A :=
  match r with
  | ARun a w => ARun a (wwin w W)
  | ALeave w => ALeave (wwin w W)
  | ARet rc w => ARet rc (wwin w W)
  end.

(** ** Window-oblivious programs *)

Definition OB {A} (m : AM A) : Prop := forall w W, m (wwin w W) = rmapw W (m w).

Lemma RR_of_OB : forall {A} (m : AM A), OB m -> forall w1 w2, EQW w1 w2 -> RR EQW EQW (m w1) (m w2).
Proof.
  intros A m Hm w1 w2 E. rewrite (EQW_to_wwin w1 w2 E), (Hm w1).
  destruct (m w1) as [a w'|w'|rc w']; cbn [rmapw RR].
  - split; [reflexivity | apply EQW_wwin].
  - apply EQW_wwin.
  - split; [reflexivity | apply EQW_wwin].
Qed.

Lemma OB_ret : forall {A} (a : A), OB (aret a). Proof. intros A a w W. reflexivity. Qed.
Lemma OB_leave : forall {A}, OB (@aleave A). Proof. intros A w W. reflexivity. Qed.
Lemma OB_return : forall {A} rc, OB (@areturn A rc). Proof. intros A rc w W. reflexivity. Qed.

Lemma OB_bind : forall {A B} (m : AM A) (f : A -> AM B), OB m -> (forall a, OB (f a)) -> OB (abind m f).
Proof.
  intros A B m f Hm Hf w W. unfold abind. rewrite (Hm w W).
  destruct (m w) as [a w'|w'|rc w']; cbn [rmapw]; [apply Hf | reflexivity | reflexivity].
Qed.

Lemma OB_if : forall {A} (b : bool) (m1 m2 : AM A), OB m1 -> OB m2 -> OB (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.

Lemma OB_gr : forall {A} (f : iregs -> A), OB (gr f). Proof. intros A f w W. reflexivity. Qed.
Lemma OB_gc : forall {A} (f : icall -> A), OB (gc f). Proof. intros A f w W. reflexivity. Qed.
Lemma OB_ur : forall f, OB (ur f). Proof. intros f w W. reflexivity. Qed.
Lemma OB_uc : forall f, OB (uc f). Proof. intros f w W. reflexivity. Qed.

Lemma OB_us : forall f, (forall s W, f (swin s W) = swin (f s) W) -> OB (us f).
Proof. intros f Hf w W. unfold us, wwin, rmapw. cbn [w_s wset_s]. rewrite Hf. reflexivity. Qed.

Lemma OB_gs : forall {A} (f : inflate_state -> A), (forall s W, f (swin s W) = f s) -> OB (gs f).
Proof. intros A f Hf w W. unfold gs, wwin, rmapw. cbn [w_s wset_s]. rewrite Hf. reflexivity. Qed.

(** reading the whole state: the continuation must not look at the window fields *)
Lemma OB_gsid : forall {B} (k : inflate_state -> AM B),
  (forall s W w', k (swin s W) w' = k s w') -> (forall s, OB (k s)) -> OB (abind (gs (fun s => s)) k).
Proof.
  intros B k Hk Hob w W. unfold abind, gs. cbv beta iota. unfold wwin at 1. cbn [w_s wset_s].
  rewrite (Hk (w_s w) W). exact (Hob (w_s w) w W).
Qed.

Lemma OB_raw_cr : forall {A} (g : iw -> A), (forall w W, g (wwin w W) = g w) -> OB (fun w => ARun (g w) w).
Proof. intros A g Hg w W. cbv beta. rewrite Hg. reflexivity. Qed.

Lemma OB_PULLBYTE : OB PULLBYTE.
Proof. intros w W. unfold PULLBYTE. cbn [wwin w_r w_c wset_s]. destruct (ir_have (w_r w) =? 0); reflexivity. Qed.

Lemma OB_NEEDBITS_k : forall k n, OB (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply OB_ret|].
  apply OB_bind; [apply OB_gr | intros b]. apply OB_if; [| apply OB_ret].
  apply OB_bind; [apply OB_PULLBYTE | intros _; apply IH].
Qed.

Ltac ob_step :=
  lazymatch goal with
  | |- OB (abind (gs (fun s => s)) _) => apply OB_gsid; [intros ? ? ?; reflexivity | intros ?]
  | |- OB (abind _ _) => apply OB_bind; [| intros ?]
  | |- OB (aret _) => apply OB_ret
  | |- OB aleave => apply OB_leave
  | |- OB (areturn _) => apply OB_return
  | |- OB (if _ then _ else _) => apply OB_if
  | |- OB (gr _) => apply OB_gr
  | |- OB (gc _) => apply OB_gc
  | |- OB (ur _) => apply OB_ur
  | |- OB (uc _) => apply OB_uc
  | |- OB (us _) => apply OB_us; intros ? ?; reflexivity
  | |- OB (NEEDBITS_k _ _) => apply OB_NEEDBITS_k
  | |- OB (NEEDBITS _) => unfold NEEDBITS; apply OB_NEEDBITS_k
  | |- OB HOLD => unfold HOLD; apply OB_gr
  | |- OB INITBITS => unfold INITBITS; apply OB_ur
  | |- OB (set_mode _) => unfold set_mode
  | |- OB (set_msg _) => unfold set_msg
  | |- OB (go_bad _) => unfold go_bad
  | |- OB (set_adler_check _) => unfold set_adler_check
  | |- OB (fun w => ARun _ w) => apply OB_raw_cr; intros ? ?; reflexivity
  | |- OB (let _ := _ in _) => cbv zeta
  end.
Ltac ob := repeat ob_step.

(** ** The arms after CHECK *)

Lemma OB_DONE : OB arm_DONE. Proof. unfold arm_DONE. ob. Qed.
Lemma OB_BAD : OB arm_BAD. Proof. unfold arm_BAD. ob. Qed.
Lemma OB_MEM : OB arm_MEM. Proof. unfold arm_MEM. ob. Qed.
Lemma OB_SYNC : OB arm_SYNC. Proof. unfold arm_SYNC. ob. Qed.
Lemma OB_LENGTH : OB arm_LENGTH.
Proof. unfold arm_LENGTH. ob. apply OB_DONE. Qed.
Lemma OB_CHECK : OB arm_CHECK.
Proof. unfold arm_CHECK. ob. apply OB_LENGTH. Qed.

Definition PostM (m : Z) : Prop := m = CHECK \/ m = LENGTH \/ m = DONE \/ m = BAD.

Lemma dispatch_mode : forall iv fl w, dispatch iv fl w =
  (if is_mode (w_s w) =? HEAD then arm_HEAD iv else if is_mode (w_s w) =? FLAGS then arm_FLAGS
    else if is_mode (w_s w) =? TIME then arm_TIME else if is_mode (w_s w) =? OS then arm_OS
    else if is_mode (w_s w) =? EXLEN then arm_EXLEN
    else if is_mode (w_s w) =? EXTRA then arm_EXTRA else if is_mode (w_s w) =? NAME then arm_NAME
    else if is_mode (w_s w) =? COMMENT then arm_COMMENT
    else if is_mode (w_s w) =? HCRC then arm_HCRC else if is_mode (w_s w) =? DICTID then arm_DICTID iv fl
    else if is_mode (w_s w) =? DICT then arm_DICT iv fl
    else if is_mode (w_s w) =? TYPE then arm_TYPE iv fl else if is_mode (w_s w) =? TYPEDO then arm_TYPEDO iv fl
    else if is_mode (w_s w) =? STORED then arm_STORED iv fl else if is_mode (w_s w) =? COPY_ then arm_COPY_
    else if is_mode (w_s w) =? COPY then arm_COPY
    else if is_mode (w_s w) =? TABLE then arm_TABLE iv fl else if is_mode (w_s w) =? LENLENS then arm_LENLENS iv fl
    else if is_mode (w_s w) =? CODELENS then arm_CODELENS iv fl else if is_mode (w_s w) =? LEN_ then arm_LEN_ iv
    else if is_mode (w_s w) =? LEN then arm_LEN iv else if is_mode (w_s w) =? LENEXT then arm_LENEXT iv
    else if is_mode (w_s w) =? DIST then arm_DIST iv
    else if is_mode (w_s w) =? DISTEXT then arm_DISTEXT iv else if is_mode (w_s w) =? MATCH then arm_MATCH iv
    else if is_mode (w_s w) =? LIT then arm_LIT
    else if is_mode (w_s w) =? CHECK then arm_CHECK else if is_mode (w_s w) =? LENGTH then arm_LENGTH
    else if is_mode (w_s w) =? DONE then arm_DONE
    else if is_mode (w_s w) =? BAD then arm_BAD else if is_mode (w_s w) =? MEM then arm_MEM else arm_SYNC) w.
Proof. intros iv fl w. reflexivity. Qed.

Lemma dispatch_CHECK : forall iv fl w, is_mode (w_s w) = CHECK -> dispatch iv fl w = arm_CHECK w.
Proof. intros iv fl w M. rewrite dispatch_mode, M. reflexivity. Qed.
Lemma dispatch_LENGTH : forall iv fl w, is_mode (w_s w) = LENGTH -> dispatch iv fl w = arm_LENGTH w.
Proof. intros iv fl w M. rewrite dispatch_mode, M. reflexivity. Qed.
Lemma dispatch_DONE : forall iv fl w, is_mode (w_s w) = DONE -> dispatch iv fl w = arm_DONE w.
Proof. intros iv fl w M. rewrite dispatch_mode, M. reflexivity. Qed.
Lemma dispatch_BAD : forall iv fl w, is_mode (w_s w) = BAD -> dispatch iv fl w = arm_BAD w.
Proof. intros iv fl w M. rewrite dispatch_mode, M. reflexivity. Qed.

(** A trip from a post-CHECK mode answers alike from two EQW states, for any machine and flush; and it is the same
    trip at every flush. *)
Theorem dispatch_post : forall iv fl w1 w2, EQW w1 w2 -> PostM (is_mode (w_s w1)) ->
  RR EQW EQW (dispatch iv fl w1) (dispatch iv fl w2).
Proof.
  intros iv fl w1 w2 E HM. pose proof E as (_ & _ & Hw).
  pose proof (WD_mode _ _ Hw) as Em.
  destruct HM as [M | [M | [M | M]]].
  - rewrite (dispatch_CHECK iv fl w1 M), (dispatch_CHECK iv fl w2 ltac:(rewrite Em; exact M)).
    exact (RR_of_OB _ OB_CHECK w1 w2 E).
  - rewrite (dispatch_LENGTH iv fl w1 M), (dispatch_LENGTH iv fl w2 ltac:(rewrite Em; exact M)).
    exact (RR_of_OB _ OB_LENGTH w1 w2 E).
  - rewrite (dispatch_DONE iv fl w1 M), (dispatch_DONE iv fl w2 ltac:(rewrite Em; exact M)).
    exact (RR_of_OB _ OB_DONE w1 w2 E).
  - rewrite (dispatch_BAD iv fl w1 M), (dispatch_BAD iv fl w2 ltac:(rewrite Em; exact M)).
    exact (RR_of_OB _ OB_BAD w1 w2 E).
Qed.

Lemma dispatch_post_fl : forall iv fl fl' w, PostM (is_mode (w_s w)) -> dispatch iv fl w = dispatch iv fl' w.
Proof.
  intros iv fl fl' w [M | [M | [M | M]]].
  - rewrite (dispatch_CHECK iv fl w M), (dispatch_CHECK iv fl' w M). reflexivity.
  - rewrite (dispatch_LENGTH iv fl w M), (dispatch_LENGTH iv fl' w M). reflexivity.
  - rewrite (dispatch_DONE iv fl w M), (dispatch_DONE iv fl' w M). reflexivity.
  - rewrite (dispatch_BAD iv fl w M), (dispatch_BAD iv fl' w M). reflexivity.
Qed.
