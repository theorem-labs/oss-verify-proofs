(** * spec/zmodel/InfBackXTrip — BK_EXTRA: inflateBack's fast trip keeps the output buffer's bytes (g-residue,
              ;        's        piece)

    [PF N f]: the output buffer is [N] long and holds a byte at EVERY index.  Every write of inflateBack's fast trip
    is [wrap8 _] or a value read from that buffer, so the trip keeps [PF] ([PS_trip]); a break carries a message only
    with mode BAD ([MS_trip]).  One structural pass over [dolen_bk] / [dodist_bk] and the copy loops. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateInv InflateInvTbl InfBack.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Definition WB (a : arr) : Prop := forall j, 0 <= arr_get a j < 256.

Lemma WB_set : forall a i v, WB a -> 0 <= v < 256 -> WB (arr_set a i v).
Proof.
  intros a i v H Hv j. rewrite arr_get_set. destruct ((i =? j) && arr_inb a i); [exact Hv | apply H].
Qed.

Definition PF (N : Z) (f : ffs) : Prop := arr_len (f_ob f) = N /\ WB (f_ob f).
Definition ffs_of (st : fstep) : ffs := match st with FCont f => f | FBreak f _ _ => f end.
Definition PS (N : Z) (st : fstep) : Prop := PF N (ffs_of st).
Definition MS (st : fstep) : Prop := match st with FBreak _ m g => g = None \/ m = BAD | FCont _ => True end.

Section P.
  Variables (N : Z) (x : ffx) (s : inflate_state).

  Lemma PF_fdrop : forall f n, PF N f -> PF N (fdrop f n). Proof. intros [] n H; exact H. Qed.
  Lemma PF_len : forall f v, PF N f -> PF N (fset_len f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_dist : forall f v, PF N f -> PF N (fset_dist f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_op : forall f v, PF N f -> PF N (fset_op f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_from : forall f v, PF N f -> PF N (fset_from f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_out : forall f v, PF N f -> PF N (fset_out f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_in : forall f v, PF N f -> PF N (fset_in f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_hold : forall f v, PF N f -> PF N (fset_hold f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_bits : forall f v, PF N f -> PF N (fset_bits f v). Proof. intros [] v H; exact H. Qed.
  Lemma PF_pull : forall f, PF N f -> PF N (fpull x f). Proof. intros [] H; exact H. Qed.
  Lemma PF_pull2 : forall f, PF N f -> PF N (fpull2_if x f).
  Proof. intros [] H. unfold fpull2_if. cbn. destruct (_ <? 15); exact H. Qed.
  Lemma PF_if : forall (c : bool) f g, PF N f -> PF N g -> PF N (if c then f else g).
  Proof. intros [] f g A B; assumption. Qed.
  Lemma PF_lit : forall f v, PF N f -> PF N (fset_ob f (arr_set (f_ob f) (f_out f) (wrap8 v))).
  Proof.
    intros [] v (L & B). unfold PF. cbn. split; [rewrite arr_len_set; exact L|]. apply WB_set; [exact B|].
    apply wrap8_range.
  Qed.

  Lemma PF_cp1 : forall f, PF N f -> PF N (cp1_bk x f).
  Proof.
    intros [i o h b l d op fr ob] (L & B). unfold cp1_bk, PF. cbn. split; [rewrite arr_len_set; exact L|].
    apply WB_set; [exact B|]. destruct fr; apply B.
  Qed.

  Lemma PF_copy_op : forall f, PF N f -> PF N (copy_op_bk x f).
  Proof.
    intros f H. unfold copy_op_bk. apply (loopZ_inv (PF N)); [exact H|].
    intros g Hg. cbn [snd]. apply PF_op. apply PF_cp1. exact Hg.
  Qed.
  Lemma PF_copy_while3 : forall f, PF N f -> PF N (copy_while3_bk x f).
  Proof.
    intros f H. unfold copy_while3_bk. apply (loopZ_inv (PF N)); [exact H|].
    intros g Hg. destruct (2 <? f_len g); cbn [snd]; [| exact Hg].
    apply PF_len. apply PF_cp1. apply PF_cp1. apply PF_cp1. exact Hg.
  Qed.
  Lemma PF_copy_do3 : forall f, PF N f -> PF N (copy_do3_bk x f).
  Proof.
    intros f H. unfold copy_do3_bk. apply (loopZ_inv (PF N)); [exact H|].
    intros g Hg. cbn [snd]. apply PF_len. apply PF_cp1. apply PF_cp1. apply PF_cp1. exact Hg.
  Qed.
  Lemma PF_copy_tail : forall f, PF N f -> PF N (copy_tail_bk x f).
  Proof.
    intros f H. unfold copy_tail_bk. destruct (negb (f_len f =? 0)); [| exact H].
    destruct (1 <? f_len (cp1_bk x f)); [apply PF_cp1 |]; apply PF_cp1; exact H.
  Qed.

  Lemma PS_if : forall (c : bool) a b, PS N a -> PS N b -> PS N (if c then a else b).
  Proof. intros [] a b A B; assumption. Qed.
  Lemma PS_cont : forall f, PF N f -> PS N (FCont f). Proof. intros f H; exact H. Qed.
  Lemma PS_break : forall f m g, PF N f -> PS N (FBreak f m g). Proof. intros f m g H; exact H. Qed.
  Lemma MS_if : forall (c : bool) a b, MS a -> MS b -> MS (if c then a else b).
  Proof. intros [] a b A B; assumption. Qed.

  Ltac pf_step :=
    match goal with
    | |- PF _ (copy_tail_bk _ _) => apply PF_copy_tail
    | |- PF _ (copy_while3_bk _ _) => apply PF_copy_while3
    | |- PF _ (copy_do3_bk _ _) => apply PF_copy_do3
    | |- PF _ (copy_op_bk _ _) => apply PF_copy_op
    | |- PF _ (fdrop _ _) => apply PF_fdrop
    | |- PF _ (fset_len _ _) => apply PF_len
    | |- PF _ (fset_dist _ _) => apply PF_dist
    | |- PF _ (fset_op _ _) => apply PF_op
    | |- PF _ (fset_from _ _) => apply PF_from
    | |- PF _ (fset_out _ _) => apply PF_out
    | |- PF _ (fpull _ _) => apply PF_pull
    | |- PF _ (fpull2_if _ _) => apply PF_pull2
    | |- PF _ (fset_ob _ (arr_set _ _ (wrap8 _))) => apply PF_lit
    | |- PF _ (if _ then _ else _) => apply PF_if
    end.
  Ltac ps_step :=
    match goal with
    | |- PS _ (if _ then _ else _) => apply PS_if
    | |- PS _ (FCont _) => apply PS_cont
    | |- PS _ (FBreak _ _ _) => apply PS_break
    end.

  Lemma PS_dodist : forall k here f, PF N f -> PS N (dodist_bk k x s here f).
  Proof.
    induction k as [|k IH]; intros here f H; [exact H|].
    cbn [dodist_bk]. repeat (first [ps_step | apply IH]); repeat pf_step; exact H.
  Qed.

  Lemma MS_dodist : forall k here f, MS (dodist_bk k x s here f).
  Proof.
    induction k as [|k IH]; intros here f; [exact I|].
    cbn [dodist_bk]. repeat (first [apply MS_if | apply IH | exact I | (left; reflexivity) | (right; reflexivity)]).
  Qed.

  Lemma PS_dolen : forall k here f, PF N f -> PS N (dolen_bk k x s here f).
  Proof.
    induction k as [|k IH]; intros here f H; [exact H|].
    cbn [dolen_bk]. repeat (first [ps_step | apply IH | apply PS_dodist]);
      repeat pf_step; exact H.
  Qed.

  Lemma MS_dolen : forall k here f, MS (dolen_bk k x s here f).
  Proof.
    induction k as [|k IH]; intros here f; [exact I|].
    cbn [dolen_bk]. repeat (first [apply MS_dodist | apply IH | apply MS_if | exact I | (left; reflexivity)
                                  | (right; reflexivity)]).
  Qed.

  Lemma PS_trip : forall f, PF N f -> PS N (fast_trip_bk x s f).
  Proof. intros f H. unfold fast_trip_bk. apply PS_dolen. apply PF_pull2. exact H. Qed.
  Lemma MS_trip : forall f, MS (fast_trip_bk x s f).
  Proof. intros f. unfold fast_trip_bk. apply MS_dolen. Qed.
End P.

