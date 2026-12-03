(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
Import ListNotations.
Open Scope Z_scope.

 
Definition cbyte (c : Z) : Prop := 0 < c < 256.
Definition ubyte (c : Z) : Prop := 0 <= c < 256.

 
Definition buf_bytes_ok (o : option (N * list Z)) : Prop :=
  match o with Some (_, s) => Forall (fun c => 0 <= c < 256) s | None => True end.
Definition msg_bytes_ok (mg : gzmsg) : Prop :=
  match mg with GzMsg _ bs => Forall (fun c => 0 < c < 256) bs | GzNoMsg => True end.

Lemma gz_bytes_ok_iff : forall g,
  gz_bytes_ok g <-> Forall (fun c => 0 < c < 256) (gz_path g) /\ msg_bytes_ok (gz_msg g)
                    /\ buf_bytes_ok (gz_in g) /\ buf_bytes_ok (gz_out g).
Proof. intros g. unfold gz_bytes_ok, msg_bytes_ok, buf_bytes_ok. tauto. Qed.

 
 
 
Lemma gz_ranges_bytes : forall g, gz_ranges g -> gz_bytes_ok g.
Proof. intros g H. unfold gz_ranges in H. tauto. Qed.

Lemma gz_bytes_ok_path : forall g, gz_bytes_ok g -> Forall (fun c => 0 < c < 256) (gz_path g).
Proof. intros g H. exact (proj1 (proj1 (gz_bytes_ok_iff g) H)). Qed.
Lemma gz_bytes_ok_msg : forall g, gz_bytes_ok g -> msg_bytes_ok (gz_msg g).
Proof. intros g H. exact (proj1 (proj2 (proj1 (gz_bytes_ok_iff g) H))). Qed.
Lemma gz_bytes_ok_in : forall g, gz_bytes_ok g -> buf_bytes_ok (gz_in g).
Proof. intros g H. exact (proj1 (proj2 (proj2 (proj1 (gz_bytes_ok_iff g) H)))). Qed.
Lemma gz_bytes_ok_out : forall g, gz_bytes_ok g -> buf_bytes_ok (gz_out g).
Proof. intros g H. exact (proj2 (proj2 (proj2 (proj1 (gz_bytes_ok_iff g) H)))). Qed.

 
Lemma gz_ranges_of : forall g,
  gz_u32 (gz_have g) /\ gz_s64 (gz_pos g) /\ gz_s32 (gz_mode g) /\ gz_s32 (gz_fd g)
  /\ gz_u32 (gz_size g) /\ gz_u32 (gz_want g) /\ gz_s32 (gz_direct g) /\ gz_s32 (gz_junk g) /\ gz_s32 (gz_how g)
  /\ gz_s32 (gz_again g) /\ gz_s64 (gz_start g) /\ gz_s32 (gz_eof g) /\ gz_s32 (gz_past g)
  /\ gz_s32 (gz_level g) /\ gz_s32 (gz_strategy g) /\ gz_s32 (gz_reset g) /\ gz_s32 (gz_finish g)
  /\ gz_s64 (gz_skip g) /\ gz_s32 (gz_err g) /\ gz_u32 (gz_avail_in g) /\ gz_u32 (gz_avail_out g) ->
  gz_bytes_ok g ->
  gz_posbound g ->      
  gz_ranges g.
Proof. intros g H B P. unfold gz_ranges. tauto. Qed.

 
Lemma gz_ranges_posbound : forall g, gz_ranges g -> gz_posbound g.
Proof. intros g H. unfold gz_ranges in H. tauto. Qed.

 
 
 
Ltac gbo_solve :=
  intros; rewrite gz_bytes_ok_iff in *; cbn;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  repeat split; first [exact I | assumption].

Lemma gz_bytes_ok_set_path : forall v g, gz_bytes_ok g -> Forall (fun c => 0 < c < 256) v ->
  gz_bytes_ok (gz_set_path v g).
Proof. gbo_solve. Qed.
Lemma gz_bytes_ok_set_in : forall v g, gz_bytes_ok g -> buf_bytes_ok v -> gz_bytes_ok (gz_set_in v g).
Proof. gbo_solve. Qed.
Lemma gz_bytes_ok_set_out : forall v g, gz_bytes_ok g -> buf_bytes_ok v -> gz_bytes_ok (gz_set_out v g).
Proof. gbo_solve. Qed.
Lemma gz_bytes_ok_set_msg : forall v g, gz_bytes_ok g -> msg_bytes_ok v -> gz_bytes_ok (gz_set_msg v g).
Proof. gbo_solve. Qed.
Lemma gz_bytes_ok_set_errmsg : forall e v g, gz_bytes_ok g -> msg_bytes_ok v -> gz_bytes_ok (gz_set_errmsg e v g).
Proof. gbo_solve. Qed.

 
Lemma gz_bytes_ok_error_m : forall g err msg alloc, gz_bytes_ok g ->
  (forall s, msg = Some s -> Forall (fun c => 0 < c < 256) s) ->
  gz_bytes_ok (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc H HS. unfold gz_error_m.
  destruct msg as [s|]; [|apply gz_bytes_ok_set_errmsg; [exact H| exact I]].
  destruct (err =? Z_MEM_ERROR); [apply gz_bytes_ok_set_errmsg; [exact H| exact I]|].
  destruct alloc as [b|]; [|apply gz_bytes_ok_set_errmsg; [exact H| exact I]].
  apply gz_bytes_ok_set_errmsg; [exact H|]. cbn.
  apply Forall_app. split; [exact (gz_bytes_ok_path g H)|].
  constructor; [lia|]. constructor; [lia|]. exact (HS s eq_refl).
Qed.

 
Lemma gz_bytes_ok_opened : forall self pblk path gm fd start, Forall (fun c => 0 < c < 256) path ->
  gz_bytes_ok (gz_opened self pblk path gm fd start).
Proof.
  intros self pblk path gm fd start H. unfold gz_opened. rewrite gz_bytes_ok_iff. cbn.
  split; [exact H|]. split; [exact I|]. split; exact I.
Qed.

 
Lemma gz_bytes_ok_reset : forall g, gz_bytes_ok g -> gz_bytes_ok (gz_reset_m g).
Proof.
  intros g H. unfold gz_reset_m. rewrite gz_bytes_ok_iff in *. cbn.
  destruct H as (H1 & _ & H3 & H4). split; [exact H1|]. split; [exact I|]. split; [exact H3| exact H4].
Qed.

 
 
 
Ltac gbo_keep := intros; unfold gz_bytes_ok in *; cbn; assumption.

Lemma gz_bytes_ok_set_self : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_self v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_have : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_have v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_next : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_next v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_pos : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_pos v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_mode : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_mode v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_fd : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_fd v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_path_blk : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_path_blk v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_size : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_size v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_want : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_want v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_direct : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_direct v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_junk : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_junk v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_how : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_how v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_again : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_again v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_start : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_start v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_eof : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_eof v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_past : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_past v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_level : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_level v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_strategy : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_strategy v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_reset : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_reset v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_finish : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_finish v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_skip : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_skip v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_err : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_err v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_next_in : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_next_in v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_avail_in : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_avail_in v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_next_out : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_next_out v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_avail_out : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_avail_out v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_strm : forall v g, gz_bytes_ok g -> gz_bytes_ok (gz_set_strm v g). Proof. gbo_keep. Qed.
Lemma gz_bytes_ok_set_x : forall h n p g, gz_bytes_ok g -> gz_bytes_ok (gz_set_x h n p g). Proof. gbo_keep. Qed.

 
 
 
Section ListBytes.
  Variable P : Z -> Prop.

  Lemma gbo_Forall_app : forall l1 l2, Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
  Proof. intros l1 l2 H1 H2. apply Forall_app. split; assumption. Qed.

  Lemma gbo_Forall_firstn : forall n l, Forall P l -> Forall P (firstn n l).
  Proof.
    induction n as [|n IH]; intros l H; [constructor|].
    destruct l as [|x l]; [constructor|]. inversion H; subst. cbn. constructor; [assumption| apply IH; assumption].
  Qed.

  Lemma gbo_Forall_skipn : forall n l, Forall P l -> Forall P (skipn n l).
  Proof.
    induction n as [|n IH]; intros l H; [exact H|].
    destruct l as [|x l]; [constructor|]. inversion H; subst. cbn. apply IH; assumption.
  Qed.

  Lemma gbo_Forall_repeat : forall x n, P x -> Forall P (repeat x n).
  Proof. intros x n H. induction n as [|n IH]; cbn; constructor; assumption. Qed.

  Lemma gbo_Forall_rev : forall l, Forall P l -> Forall P (rev l).
  Proof. intros l H. apply Forall_rev. exact H. Qed.

   
  Lemma gbo_Forall_set_nth : forall k x l, Forall P l -> P x -> Forall P (firstn k l ++ x :: skipn (S k) l).
  Proof.
    intros k x l H Hx. apply gbo_Forall_app; [apply gbo_Forall_firstn; exact H|].
    constructor; [exact Hx| apply gbo_Forall_skipn; exact H].
  Qed.
End ListBytes.
