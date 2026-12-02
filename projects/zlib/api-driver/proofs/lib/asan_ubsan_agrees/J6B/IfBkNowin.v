(*            (E24b, IfBk6): nothing in inflate_fast's back mode reads a window array, neither [x_window] nor the
   state's [is_window].  So the back-mode walk may run on the state with its window emptied ([snowin]), whose
   standard precondition (window = output buffer, length 0) holds. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastSafe.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition snowin (s : inflate_state) : inflate_state := iset_window s (arr_make 0 0).

(* x and s agree on everything back mode reads *)
Definition xagree (x x' : ffx) : Prop :=
  x_input x' = x_input x /\ x_beg x' = x_beg x /\ x_whave x' = x_whave x /\ x_sane x' = x_sane x
  /\ x_wnext x' = x_wnext x /\ x_wsize x' = x_wsize x /\ x_lmask x' = x_lmask x /\ x_dmask x' = x_dmask x.
Definition sagree (s s' : inflate_state) : Prop :=
  is_distcode s' = is_distcode s /\ is_lencode s' = is_lencode s /\ (forall p i, code_at s' p i = code_at s p i).

Lemma copy_op_bk_x : forall x x' f, copy_op_bk x' f = copy_op_bk x f. Proof. reflexivity. Qed.
Lemma copy_while3_bk_x : forall x x' f, copy_while3_bk x' f = copy_while3_bk x f. Proof. reflexivity. Qed.
Lemma copy_do3_bk_x : forall x x' f, copy_do3_bk x' f = copy_do3_bk x f. Proof. reflexivity. Qed.
Lemma copy_tail_bk_x : forall x x' f, copy_tail_bk x' f = copy_tail_bk x f. Proof. reflexivity. Qed.
Lemma fpull_x : forall x x' f, x_input x' = x_input x -> fpull x' f = fpull x f.
Proof. intros x x' f H. unfold fpull. rewrite H. reflexivity. Qed.
Lemma fpull2_if_x : forall x x' f, x_input x' = x_input x -> fpull2_if x' f = fpull2_if x f.
Proof. intros x x' f H. unfold fpull2_if. rewrite !(fpull_x x x') by exact H. reflexivity. Qed.

Local Ltac agree_rw x x' s s' XA SA :=
  destruct XA as (Ain & Abeg & Awh & Asane & Awn & Aws & Alm & Adm);
  destruct SA as (Sdc & Slc & Sca);
  repeat rewrite (copy_op_bk_x x x'); repeat rewrite (copy_while3_bk_x x x');
  repeat rewrite (copy_do3_bk_x x x'); repeat rewrite (copy_tail_bk_x x x');
  repeat rewrite (fpull_x x x' _ Ain); repeat rewrite (fpull2_if_x x x' _ Ain);
  rewrite ?Abeg, ?Awh, ?Asane, ?Awn, ?Aws, ?Alm, ?Adm, ?Sdc, ?Slc, ?Sca.

Lemma dodist_bk_agree : forall k x x' s s' here f, xagree x x' -> sagree s s' ->
  dodist_bk k x' s' here f = dodist_bk k x s here f.
Proof.
  induction k as [|k IH]; intros x x' s s' here f XA SA; [reflexivity|].
  pose proof (fun h g => IH x x' s s' h g XA SA) as IH'.
  cbn [dodist_bk]. agree_rw x x' s s' XA SA. rewrite ?IH'. reflexivity.
Qed.

Lemma dolen_bk_agree : forall k x x' s s' here f, xagree x x' -> sagree s s' ->
  dolen_bk k x' s' here f = dolen_bk k x s here f.
Proof.
  induction k as [|k IH]; intros x x' s s' here f XA SA; [reflexivity|].
  pose proof (fun h g => IH x x' s s' h g XA SA) as IH'.
  pose proof (fun h g => dodist_bk_agree 4 x x' s s' h g XA SA) as DD.
  cbn [dolen_bk]. agree_rw x x' s s' XA SA. rewrite ?IH', ?DD. reflexivity.
Qed.

Lemma fast_trip_bk_agree : forall x x' s s' f, xagree x x' -> sagree s s' ->
  fast_trip_bk x' s' f = fast_trip_bk x s f.
Proof.
  intros x x' s s' f XA SA. pose proof (fun h g => dolen_bk_agree 4 x x' s s' h g XA SA) as DL.
  unfold fast_trip_bk. agree_rw x x' s s' XA SA. rewrite DL. reflexivity.
Qed.

Lemma sagree_snowin : forall s, sagree s (snowin s).
Proof.
  intros s. split; [reflexivity|]. split; [reflexivity|].
  intros p i. unfold code_at. destruct p; reflexivity.
Qed.

(* the same for InffastSafe's checker *)
Lemma window_ok_agree : forall x x' ON WN f, xagree x x' -> window_ok x' ON WN f = window_ok x ON WN f.
Proof. intros x x' ON WN f (Ain & Abeg & Awh & Asane & Awn & Aws & Alm & Adm). unfold window_ok. rewrite Awn, Aws. reflexivity. Qed.

Lemma dodist_ok_agree : forall k x x' s s' IN ON WN here f, xagree x x' -> sagree s s' ->
  dodist_ok x' s' IN ON WN k here f = dodist_ok x s IN ON WN k here f.
Proof.
  induction k as [|k IH]; intros x x' s s' IN ON WN here f XA SA; [reflexivity|].
  pose proof (fun h g => IH x x' s s' IN ON WN h g XA SA) as IH'.
  pose proof (fun g => window_ok_agree x x' ON WN g XA) as WA.
  cbn [dodist_ok]. rewrite ?WA. agree_rw x x' s s' XA SA. rewrite ?IH'. reflexivity.
Qed.

Lemma dolen_ok_agree : forall k x x' s s' IN ON WN here f, xagree x x' -> sagree s s' ->
  dolen_ok x' s' IN ON WN k here f = dolen_ok x s IN ON WN k here f.
Proof.
  induction k as [|k IH]; intros x x' s s' IN ON WN here f XA SA; [reflexivity|].
  pose proof (fun h g => IH x x' s s' IN ON WN h g XA SA) as IH'.
  pose proof (fun h g => dodist_ok_agree 4 x x' s s' IN ON WN h g XA SA) as DD.
  cbn [dolen_ok]. agree_rw x x' s s' XA SA. rewrite ?IH', ?DD. reflexivity.
Qed.

Lemma trip_ok_agree : forall x x' s s' IN ON WN f, xagree x x' -> sagree s s' ->
  trip_ok x' s' IN ON WN f = trip_ok x s IN ON WN f.
Proof.
  intros x x' s s' IN ON WN f XA SA. pose proof (fun h g => dolen_ok_agree 4 x x' s s' IN ON WN h g XA SA) as DL.
  unfold trip_ok. agree_rw x x' s s' XA SA. rewrite DL. reflexivity.
Qed.

(* pointwise-equal steps iterate equally *)
Lemma iterK_nat_ext : forall {A B} n (st st' : A -> A + B) a, (forall a, st' a = st a) -> iterK_nat n st' a = iterK_nat n st a.
Proof.
  intros A B n. induction n as [|n IH]; intros st st' a H; cbn [iterK_nat]; [reflexivity|].
  rewrite H. destruct (st a); [apply IH; exact H | reflexivity].
Qed.
Lemma iterZ_ext : forall {A B} n (st st' : A -> A + B) dflt a, (forall a, st' a = st a) -> iterZ n st' dflt a = iterZ n st dflt a.
Proof. intros A B n st st' dflt a H. rewrite !iterZ_nat. rewrite (iterK_nat_ext _ st st' a H). reflexivity. Qed.
