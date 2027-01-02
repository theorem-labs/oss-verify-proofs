(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState.
Import ListNotations.
Local Open Scope Z_scope.

Definition sys_absent_ok (s : sysS) : Prop :=
  (forall fd, desc_of s fd <> None -> s_absent s = false) /\ (s_absent s = true -> s_size s = 0).

 
Lemma ft_absent : forall s n, s_absent (file_truncate s n) = s_absent s.
Proof. intros s n. unfold file_truncate. destruct (n <? zmin (s_size s) FILE_MAX); reflexivity. Qed.
Lemma ft_size : forall s n, s_size (file_truncate s n) = n.
Proof. intros s n. unfold file_truncate. destruct (n <? zmin (s_size s) FILE_MAX); reflexivity. Qed.
Lemma ft_fds : forall s n, s_fds (file_truncate s n) = s_fds s.
Proof. intros s n. unfold file_truncate. destruct (n <? zmin (s_size s) FILE_MAX); reflexivity. Qed.
Lemma fci_absent : forall s pos src n, s_absent (file_copy_in s pos src n) = s_absent s.
Proof. intros s pos src n. unfold file_copy_in. destruct (pos <? FILE_MAX); reflexivity. Qed.
Lemma set_slot_absent : forall s i d, s_absent (set_slot s i d) = s_absent s.
Proof. reflexivity. Qed.
Lemma with_size_absent : forall s n, s_absent (with_size s n) = s_absent s.
Proof. reflexivity. Qed.
Lemma if_absent : forall (b : bool) (x y : sysS), s_absent (if b then x else y) = if b then s_absent x else s_absent y.
Proof. intros b x y. destruct b; reflexivity. Qed.

Lemma desc_of_fds : forall s s' fd, s_fds s' = s_fds s -> desc_of s' fd = desc_of s fd.
Proof. intros s s' fd F. unfold desc_of, fd_slot. rewrite F. reflexivity. Qed.

 
Lemma ok_of_absent_false : forall s, s_absent s = false -> sys_absent_ok s.
Proof. intros s A. split; [intros; exact A| intros T; congruence]. Qed.

 
Lemma ok_of_same : forall s s', s_absent s' = s_absent s -> s_size s' = s_size s -> s_fds s' = s_fds s ->
  sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s s' A Sz F [O1 O2]. split.
  - intros fd D. rewrite A. apply (O1 fd). rewrite <- (desc_of_fds s s' fd F). exact D.
  - rewrite A, Sz. exact O2.
Qed.

 
Lemma nfds_open_zero_desc_none : forall s, nfds_open s = 0 -> forall fd, desc_of s fd = None.
Proof.
  intros s H fd. unfold desc_of.
  destruct ((fd <? FD_BASE) || (fd >=? FD_BASE + NFD)) eqn:R; [reflexivity|].
  apply orb_false_iff in R as [R1 R2]. apply Z.ltb_ge in R1. rewrite Z.geb_leb in R2. apply Z.leb_gt in R2.
  unfold fd_slot.
  destruct (d_used (nth (Z.to_nat (fd - FD_BASE)) (s_fds s) desc_zero) =? 0) eqn:U; [reflexivity| exfalso].
  apply Z.eqb_neq in U.
  set (i := Z.to_nat (fd - FD_BASE)) in U.
  assert (HN : (i < Z.to_nat NFD)%nat) by (subst i; unfold FD_BASE, NFD in *; lia).
  assert (HL : (i < length (s_fds s))%nat).
  { destruct (Nat.lt_ge_cases i (length (s_fds s))) as [L|L]; [exact L|].
    rewrite nth_overflow in U by exact L. cbn in U. congruence. }
  assert (HF : (i < length (firstn (Z.to_nat NFD) (s_fds s)))%nat) by (rewrite length_firstn; lia).
  assert (E : nth i (firstn (Z.to_nat NFD) (s_fds s)) desc_zero = nth i (s_fds s) desc_zero).
  { rewrite <- (firstn_skipn (Z.to_nat NFD) (s_fds s)) at 2. rewrite app_nth1 by exact HF. reflexivity. }
  assert (HIn : In (nth i (s_fds s) desc_zero) (filter (fun d => negb (d_used d =? 0)) (firstn (Z.to_nat NFD) (s_fds s)))).
  { apply filter_In. split.
    - rewrite <- E. apply nth_In. exact HF.
    - rewrite (proj2 (Z.eqb_neq _ _) U). reflexivity. }
  unfold nfds_open in H.
  destruct (filter (fun d => negb (d_used d =? 0)) (firstn (Z.to_nat NFD) (s_fds s))) as [|x l]; [destruct HIn|].
  cbn [length] in H. lia.
Qed.

Lemma sysm_unlink_ok_closed : forall s r s', sysm_unlink s = (r, s') -> r = 0 ->
  (forall fd, desc_of s fd = None) /\ (forall fd, desc_of s' fd = None) /\ s_absent s' = true /\ s_size s' = 0.
Proof.
  intros s r s' H R. unfold sysm_unlink in H.
  destruct (s_absent s || negb (nfds_open s =? 0)) eqn:C; injection H as <- <-; [discriminate R|].
  apply orb_false_iff in C as [_ C]. apply negb_false_iff in C. apply Z.eqb_eq in C.
  pose proof (nfds_open_zero_desc_none s C) as N.
  split; [exact N|]. split; [| split].
  - intros fd. rewrite (desc_of_fds s _ fd); [exact (N fd)|]. cbn [s_fds with_absent]. apply ft_fds.
  - reflexivity.
  - cbn [s_size with_absent]. apply ft_size.
Qed.

 
 
Ltac split_cases :=
  repeat (match goal with
          | |- context [if ?b then _ else _] => destruct b
          | |- context [match ?x with Some _ => _ | None => _ end] => destruct x
          end; cbv beta iota).

 
Lemma sys_absent_ok_zero : sys_absent_ok sys_zero.
Proof. apply ok_of_absent_false. reflexivity. Qed.

Lemma sys_absent_ok_reset : forall s, sys_absent_ok (sysm_reset s).
Proof. intros s. apply ok_of_absent_false. reflexivity. Qed.

Lemma sys_absent_ok_file_set : forall s src n null s', sysm_file_set s src n null = (0, s') -> sys_absent_ok s'.
Proof.
  intros s src n null s' H. apply ok_of_absent_false. revert H. unfold sysm_file_set. cbv beta zeta.
  split_cases; intros H; first [discriminate H | injection H; intros; subst;
    cbn [s_absent with_size with_bytes]; rewrite ft_absent; reflexivity].
Qed.

 
Lemma tick_absent_ok : forall s k en s', tick s k = (en, s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof. intros s k en s' H OK. unfold tick in H. injection H as _ <-. apply (ok_of_same s); [reflexivity ..| exact OK]. Qed.

Lemma sysm_plan_absent_ok : forall s kind entries n null, sys_absent_ok s -> sys_absent_ok (sysm_plan s kind entries n null).
Proof.
  intros s kind entries n null OK. unfold sysm_plan.
  destruct (kind >=? NKINDS); cbv zeta; (apply (ok_of_same s); [reflexivity ..| exact OK]).
Qed.

 
 
Lemma open_commit_absent_ok : forall s flags fd s', open_commit s flags = (fd, s') -> sys_absent_ok s'.
Proof.
  intros s flags fd s' H. apply ok_of_absent_false. revert H. unfold open_commit. cbv beta zeta.
  destruct (s_absent s) eqn:EA; [| destruct (negb (Z.land flags O_TRUNC =? 0))]; cbv beta iota;
    split_cases; intros H; injection H as _ <-;
    rewrite ?set_slot_absent, ?ft_absent; first [reflexivity | exact EA].
Qed.

Lemma sysm_open_absent_ok : forall s e flags r e' s', sysm_open s e flags = (r, e', s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s e flags r e' s' H OK. revert H. unfold sysm_open. cbv beta zeta. split_cases.
  - intros H. injection H as _ _ <-. exact OK.
  - destruct (open_commit s flags) as [fd0 s0] eqn:OC. intros H. injection H as _ _ <-. exact (open_commit_absent_ok _ _ _ _ OC).
Qed.

Lemma sys_open_absent_ok : forall s e flags r e' s', sys_open s e flags = (r, e', s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s e flags r e' s' H OK. revert H. unfold sys_open.
  destruct (tick s K_OPEN) as [en s1] eqn:T. pose proof (tick_absent_ok _ _ _ _ T OK) as OK1.
  cbv beta iota zeta. split_cases;
    first [ intros H; injection H as _ _ <-; exact OK1
          | destruct (open_commit s1 flags) as [fd0 s0] eqn:OC; intros H; injection H as _ _ <-;
            exact (open_commit_absent_ok _ _ _ _ OC) ].
Qed.

 
 
Ltac fd_op_leaf A :=
  intros H; injection H as _ _ <-; apply ok_of_absent_false;
  rewrite ?set_slot_absent, ?with_size_absent, ?fci_absent; exact A.

 
Ltac top_cases :=
  repeat match goal with
         | |- (if ?b then _ else _) = _ -> _ => destruct b; cbv beta iota
         | |- (match ?o with Some _ => _ | None => _ end) = _ -> _ => destruct o; cbv beta iota
         end.

 
Lemma pair_snd_eq : forall (X Y : Type) (a x : X) (b y : Y), (a, b) = (x, y) -> b = y.
Proof. intros X Y a x b y H. injection H as _ E. exact E. Qed.

Lemma if_false : forall (c x y : bool), x = false -> y = false -> (if c then x else y) = false.
Proof. intros c x y X Y. destruct c; assumption. Qed.



Ltac fd_leaf A :=
  intros H; apply pair_snd_eq in H; rewrite <- H; clear H;
  apply ok_of_absent_false;
  repeat first [ rewrite set_slot_absent | rewrite if_absent | rewrite with_size_absent | rewrite fci_absent
               | rewrite ft_absent ];
  repeat (apply if_false);
  lazymatch type of A with ?L = false => lazymatch goal with |- L = false => exact A end end.

Lemma sys_read_absent_ok : forall s e fd n buf_null r e' bs s',
  sys_read s e fd n buf_null = (r, e', bs, s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s e fd n buf_null r e' bs s' H OK. revert H. unfold sys_read.
  destruct (tick s K_READ) as [en s1] eqn:T. pose proof (tick_absent_ok _ _ _ _ T OK) as OK1.
  cbv beta iota zeta. destruct (desc_of s1 fd) as [d|] eqn:D.
  2: { intros H. injection H as _ _ _ <-. exact OK1. }
  pose proof (proj1 OK1 fd ltac:(rewrite D; discriminate)) as A.
  cbv beta iota. top_cases.
  all: fd_leaf A.
Qed.

Lemma sys_write_absent_ok : forall s e fd src n buf_null r e' s',
  sys_write s e fd src n buf_null = (r, e', s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s e fd src n buf_null r e' s' H OK. revert H. unfold sys_write.
  destruct (tick s K_WRITE) as [en s1] eqn:T. pose proof (tick_absent_ok _ _ _ _ T OK) as OK1.
  cbv beta iota zeta. destruct (desc_of s1 fd) as [d|] eqn:D.
  2: { intros H. injection H as _ _ <-. exact OK1. }
  pose proof (proj1 OK1 fd ltac:(rewrite D; discriminate)) as A.
  cbv beta iota. top_cases.
  all: fd_leaf A.
Qed.

Lemma sys_lseek_absent_ok : forall s e fd off whence r e' s',
  sys_lseek s e fd off whence = (r, e', s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s e fd off whence r e' s' H OK. revert H. unfold sys_lseek.
  destruct (tick s K_LSEEK) as [en s1] eqn:T. pose proof (tick_absent_ok _ _ _ _ T OK) as OK1.
  cbv beta iota zeta. destruct (desc_of s1 fd) as [d|] eqn:D.
  2: { intros H. injection H as _ _ <-. exact OK1. }
  pose proof (proj1 OK1 fd ltac:(rewrite D; discriminate)) as A.
  cbv beta iota. top_cases.
  all: fd_leaf A.
Qed.

Lemma sys_close_absent_ok : forall s e fd r e' s', sys_close s e fd = (r, e', s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s e fd r e' s' H OK. revert H. unfold sys_close.
  destruct (tick s K_CLOSE) as [en s1] eqn:T. pose proof (tick_absent_ok _ _ _ _ T OK) as OK1.
  cbv beta iota zeta. destruct (desc_of s1 fd) as [d|] eqn:D.
  2: { intros H. injection H as _ _ <-. exact OK1. }
  pose proof (proj1 OK1 fd ltac:(rewrite D; discriminate)) as A.
  cbv beta iota. top_cases.
  all: fd_leaf A.
Qed.

Lemma sys_fcntl_absent_ok : forall s e fd cmd arg r e' s', sys_fcntl s e fd cmd arg = (r, e', s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s e fd cmd arg r e' s' H OK. revert H. unfold sys_fcntl.
  destruct (tick s K_FCNTL) as [en s1] eqn:T. pose proof (tick_absent_ok _ _ _ _ T OK) as OK1.
  cbv beta iota zeta. destruct (desc_of s1 fd) as [d|] eqn:D.
  2: { intros H. injection H as _ _ <-. exact OK1. }
  pose proof (proj1 OK1 fd ltac:(rewrite D; discriminate)) as A.
  cbv beta iota. top_cases.
  all: fd_leaf A.
Qed.

Lemma sysm_close_absent_ok : forall s e fd r e' s', sysm_close s e fd = (r, e', s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s e fd r e' s' H OK. revert H. unfold sysm_close. destruct (desc_of s fd) as [d|] eqn:D.
  2: { intros H. injection H as _ _ <-. exact OK. }
  pose proof (proj1 OK fd ltac:(rewrite D; discriminate)) as A.
  fd_op_leaf A.
Qed.

 
Lemma sysm_reset_absent_ok : forall s, sys_absent_ok s -> sys_absent_ok (sysm_reset s).
Proof. intros s _. exact (sys_absent_ok_reset s). Qed.

Lemma sysm_file_set_absent_ok : forall s src n null r s', sysm_file_set s src n null = (r, s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s src n null r s' H OK. revert H. unfold sysm_file_set. cbv beta zeta.
  split_cases; intros H; injection H as _ <-; first [exact OK | apply ok_of_absent_false;
    cbn [s_absent with_size with_bytes]; rewrite ft_absent; reflexivity].
Qed.

Lemma sysm_unlink_absent_ok : forall s r s', sysm_unlink s = (r, s') -> sys_absent_ok s -> sys_absent_ok s'.
Proof.
  intros s r s' H OK. destruct (Z.eq_dec r 0) as [R|R].
  - pose proof (sysm_unlink_ok_closed s r s' H R) as (_ & N' & _ & Sz). split.
    + intros fd D. exfalso. exact (D (N' fd)).
    + intros _. exact Sz.
  - unfold sysm_unlink in H. destruct (s_absent s || negb (nfds_open s =? 0)); injection H as R' <-; [exact OK| lia].
Qed.
