(*         (Part D, FG (C),           ): SAFEG6x's header case, part 5: when the front's flush leaves bytes pending
   (no room left: avail_out 0), the header pass returns (Some) and never goes on to the blocks. Every header step only
   adds pending bytes, and a flush with no room keeps them, so each flush check of EXTRA / NAME / COMMENT / HCRC
   returns, and HCRC's final one always runs (hdr_some). Defl6x_G.dsafe6x asks bsafe_f for every Y with
   HX = (Y, None), with no "the front went on" guard; this covers the states where the front would have returned. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Defl6x_G.
Import ListNotations.
Local Open Scope Z_scope.

(** no room for output, bytes pending, fewer than 8 bits held, the pending count inside the buffer *)
Definition NR (s : deflate_state) : Prop :=
  cs_avail_out (ds_strm s) = 0 /\ 0 < ds_pending s <= ds_pending_buf_size s /\ ds_pending_buf_size s < 2 ^ 31
  /\ 0 <= ds_bi_valid s < 8.

Lemma fp_pbs : forall s, ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s.
Proof.
  intros s. destruct s. unfold flush_pending, tr_flush_bits, bi_flush, put_short, put_byte. cbn.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

(** a flush with no room keeps NR and the pending count *)
Lemma NR_flush : forall s, NR s -> NR (flush_pending s) /\ ds_pending (flush_pending s) = ds_pending s.
Proof.
  intros s (A & P & Z & B).
  pose proof (ZdDeqEarlyU.flush_pending_counts s ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (F1 & F2 & _ & _ & _ & F6).
  assert (BB : ZArmsD.dslp_bit_bytes (ds_bi_valid s) = 0).
  { unfold ZArmsD.dslp_bit_bytes. destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia|].
    destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia | reflexivity]. }
  rewrite BB, A in F1. rewrite A, BB in F2.
  assert (E : ds_pending (flush_pending s) = ds_pending s) by lia.
  split; [| exact E]. unfold NR. rewrite fp_pbs, E. split; [lia|]. split; [lia|]. split; [lia | exact F6].
Qed.

Lemma NR_put : forall s v, NR s -> ds_pending s < ds_pending_buf_size s -> NR (put_byte s v).
Proof. intros s v (A & P & Z & B) L. destruct s; cbn in *. unfold NR; cbn. lia. Qed.

Lemma NR_hcrc : forall gzh s b, NR s -> NR (hcrc_update gzh s b).
Proof. intros gzh s b H. unfold hcrc_update, crc_pending. destruct (_ && _); [destruct s; exact H | exact H]. Qed.

(** the NAME / COMMENT loop with no room: a full buffer's flush check returns, so a finished loop kept NR *)
Lemma str_loop_NR : forall n gzh str s beg s2 beg2, NR s -> str_loop n gzh str s beg = inl (s2, beg2) -> NR s2.
Proof.
  induction n as [|n IH]; intros gzh str s beg s2 beg2 H E.
  - cbn [str_loop] in E. injection E as <- <-. exact H.
  - cbn [str_loop] in E. destruct (Z.eqb_spec (ds_pending s) (ds_pending_buf_size s)) as [Q|Q].
    + pose proof (NR_flush (hcrc_update gzh s beg) (NR_hcrc gzh s beg H)) as (_ & Ep).
      assert (Pn : negb (ds_pending (flush_pending (hcrc_update gzh s beg)) =? 0) = true).
      { rewrite Ep. destruct H as (_ & P & _). apply negb_true_iff, Z.eqb_neq.
        unfold hcrc_update, crc_pending. destruct (_ && _); [destruct s; cbn in *; lia | lia]. }
      cbv beta iota zeta in E. rewrite Pn in E. cbv beta iota in E. discriminate E.
    + cbv beta iota zeta in E.
      assert (H1 : NR (put_byte (set_gzindex s (ds_gzindex s + 1)) (buf_get str (ds_gzindex s)))).
      { apply NR_put; [destruct s; exact H|]. destruct H as (_ & P & _). destruct s; cbn in *; lia. }
      destruct (buf_get str (ds_gzindex s) =? 0).
      * injection E as <- <-. exact H1.
      * exact (IH _ _ _ _ _ _ H1 E).
Qed.

Lemma NR_status : forall s v, NR s -> NR (set_status s v). Proof. intros s v H. destruct s; exact H. Qed.
Lemma NR_adler : forall s a, NR s -> NR (set_strm s (cset_adler (ds_strm s) a)).
Proof. intros s a H. destruct s; exact H. Qed.
Lemma NR_gzindex : forall s v, NR s -> NR (set_gzindex s v). Proof. intros s v H. destruct s; exact H. Qed.

Definition hstat3 (st : Z) : Prop := st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE.

(** EXTRA_STATE with no room: the copy loop's first check returns when the field does not fit; otherwise the field
    is copied whole and NR stays *)
Lemma extra_NR : forall gzh s, NR s -> (ds_status s = EXTRA_STATE \/ hstat3 (ds_status s)) ->
  snd (deflate_extra_state gzh s) = None -> NR (fst (deflate_extra_state gzh s)) /\ hstat3 (ds_status (fst (deflate_extra_state gzh s))).
Proof.
  intros gzh s H S E. unfold deflate_extra_state in *.
  destruct (Z.eqb_spec (ds_status s) EXTRA_STATE) as [X|X]; cbn [negb] in E |- *.
  2: { split; [exact H|]. destruct S as [S|S]; [contradiction | exact S]. }
  destruct (gzh_extra gzh) as [l|]; cbn [fst snd] in E |- *.
  2: { split; [apply NR_status; exact H | left; reflexivity]. }
  set (lft := wrap32 (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)) in *.
  assert (L0 : 0 <= lft).
  { subst lft. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    apply Z.mod_pos_bound. lia. }
  clearbody lft.
  cbn [extra_loop] in E |- *.
  destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + lft)) as [LT|GE].
  - (* the field does not fit: copy, flush with no room, return *)
    exfalso. revert E. cbv beta iota zeta.
    match goal with |- context [flush_pending ?T] => assert (H1 : NR T) end.
    { apply NR_gzindex, NR_hcrc. destruct H as (A & P & Z & B). unfold copy_extra.
      destruct s; cbn in *. unfold NR; cbn. lia. }
    match goal with |- context [flush_pending ?T] =>
      pose proof (NR_flush T H1) as (_ & Ep);
      assert (Pn : negb (ds_pending (flush_pending T) =? 0) = true)
        by (rewrite Ep; destruct H1 as (_ & P & _); apply negb_true_iff, Z.eqb_neq; lia);
      rewrite Pn end.
    cbn. intros E'. discriminate E'.
  - (* the field fits: copied whole *)
    cbv beta iota zeta. split.
    + apply NR_status, NR_gzindex, NR_hcrc. destruct H as (A & P & Z & B). unfold copy_extra.
      destruct s; cbn in *. unfold NR; cbn. lia.
    + left. reflexivity.
Qed.

Lemma str_state_NR : forall gzh s,
  NR s -> hstat3 (ds_status s) ->
  snd (deflate_name_state gzh s) = None ->
  NR (fst (deflate_name_state gzh s)) /\ (ds_status (fst (deflate_name_state gzh s)) = COMMENT_STATE
                                          \/ ds_status (fst (deflate_name_state gzh s)) = HCRC_STATE).
Proof.
  intros gzh s H S E. unfold deflate_name_state in *.
  destruct (Z.eqb_spec (ds_status s) NAME_STATE) as [X|X]; cbn [negb] in E |- *.
  2: { split; [exact H|]. destruct S as [S|[S|S]]; [contradiction | left; exact S | right; exact S]. }
  destruct (gzh_name gzh) as [l|]; cbn [fst snd] in E |- *.
  2: { split; [apply NR_status; exact H | left; reflexivity]. }
  match goal with |- context [str_loop ?n gzh ?str s (ds_pending s)] =>
    destruct (str_loop n gzh str s (ds_pending s)) as [[s1 beg1]|s1] eqn:EL end;
    cbn [fst snd] in E |- *; [|discriminate E].
  pose proof (str_loop_NR _ _ _ _ _ _ _ H EL) as H1.
  split; [apply NR_status, NR_gzindex, NR_hcrc; exact H1 | left; reflexivity].
Qed.

Lemma cm_state_NR : forall gzh s,
  NR s -> (ds_status s = COMMENT_STATE \/ ds_status s = HCRC_STATE) ->
  snd (deflate_comment_state gzh s) = None ->
  NR (fst (deflate_comment_state gzh s)) /\ ds_status (fst (deflate_comment_state gzh s)) = HCRC_STATE.
Proof.
  intros gzh s H S E. unfold deflate_comment_state in *.
  destruct (Z.eqb_spec (ds_status s) COMMENT_STATE) as [X|X]; cbn [negb] in E |- *.
  2: { split; [exact H|]. destruct S as [S|S]; [contradiction | exact S]. }
  destruct (gzh_comment gzh) as [l|]; cbn [fst snd] in E |- *.
  2: { split; [apply NR_status; exact H | reflexivity]. }
  match goal with |- context [str_loop ?n gzh ?str s (ds_pending s)] =>
    destruct (str_loop n gzh str s (ds_pending s)) as [[s1 beg1]|s1] eqn:EL end;
    cbn [fst snd] in E |- *; [|discriminate E].
  pose proof (str_loop_NR _ _ _ _ _ _ _ H EL) as H1.
  split; [apply NR_status, NR_hcrc; exact H1 | reflexivity].
Qed.

(** HCRC_STATE with no room returns: at its room check, or at the final flush check *)
Lemma hcrc_NR : forall gzh s, NR s -> ds_status s = HCRC_STATE -> snd (deflate_hcrc_state gzh s) <> None.
Proof.
  intros gzh s H S. unfold deflate_hcrc_state.
  rewrite (proj2 (Z.eqb_eq _ _) S). cbn [negb].
  assert (FIN : forall t, NR t -> snd (let x := flush_pending (set_status t BUSY_STATE) in
                                      if negb (ds_pending x =? 0) then need_room x else (x, None)) <> None).
  { intros t Ht. cbv zeta. pose proof (NR_flush (set_status t BUSY_STATE) (NR_status t _ Ht)) as (_ & Ep).
    assert (Pn : negb (ds_pending (flush_pending (set_status t BUSY_STATE)) =? 0) = true).
    { rewrite Ep. destruct Ht as (_ & P & _). apply negb_true_iff, Z.eqb_neq. destruct t; cbn in *; lia. }
    rewrite Pn. unfold need_room. cbn. discriminate. }
  destruct (negb (gzh_hcrc gzh =? 0)).
  - destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + 2)) as [LT|GE].
    + pose proof (NR_flush s H) as (_ & Ep).
      assert (Pn : negb (ds_pending (flush_pending s) =? 0) = true).
      { rewrite Ep. destruct H as (_ & P & _). apply negb_true_iff, Z.eqb_neq. lia. }
      cbv beta iota zeta. rewrite Pn. unfold need_room. cbn. discriminate.
    + cbv beta iota zeta. apply FIN.
      assert (H2 : NR (put_byte (put_byte s (Z.land (cs_adler (ds_strm s)) 255))
                         (Z.land (Z.shiftr (cs_adler (ds_strm s)) 8) 255))).
      { apply NR_put; [apply NR_put; [exact H | lia] | destruct s; cbn in *; lia]. }
      apply NR_adler. exact H2.
  - cbv beta iota zeta. apply FIN. exact H.
Qed.

(** the header pass from a header state with no room never goes on *)
Theorem hdr_some : forall gzh s, NR s -> (ds_status s = EXTRA_STATE \/ hstat3 (ds_status s)) ->
  snd (Defl6x_G.hdr_x gzh s) <> None.
Proof.
  intros gzh s H S. unfold Defl6x_G.hdr_x.
  assert (NG : (ds_status s =? GZIP_STATE) = false).
  { apply Z.eqb_neq. destruct S as [S|[S|[S|S]]]; rewrite S; discriminate. }
  rewrite NG. cbv beta iota. unfold Defl6x_G.from_extra.
  pose proof (extra_NR gzh s H S) as EX.
  destruct (deflate_extra_state gzh s) as [s1 [rc|]]; cbn [fst snd] in EX |- *; [discriminate|].
  destruct (EX eq_refl) as (H1 & S1). unfold Defl6x_G.from_name.
  pose proof (str_state_NR gzh s1 H1 S1) as NM.
  destruct (deflate_name_state gzh s1) as [s2 [rc|]]; cbn [fst snd] in NM |- *; [discriminate|].
  destruct (NM eq_refl) as (H2 & S2). unfold Defl6x_G.from_comment.
  pose proof (cm_state_NR gzh s2 H2 S2) as CM.
  destruct (deflate_comment_state gzh s2) as [s3 [rc|]]; cbn [fst snd] in CM |- *; [discriminate|].
  destruct (CM eq_refl) as (H3 & S3). exact (hcrc_NR gzh s3 H3 S3).
Qed.
