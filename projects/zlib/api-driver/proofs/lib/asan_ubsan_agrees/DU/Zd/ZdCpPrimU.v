(*              (C', the budget through deflate_gm,           ): the measure phi = (strstart - block_start) + lookahead
   + avail_in never rises inside deflate(). Here: the primitives' effect on the four fields, fill_window (the span
   and lookahead + avail_in both kept: a read moves n bytes from avail_in to lookahead, a slide moves strstart and
   block_start together), the flushes (block_start := strstart), and the fast / rle / huff strategies, whose steps
   move bytes from lookahead to strstart. Their only side fact is 0 <= span at each flush, which they keep themselves
   (span only grows between flushes and a flush zeroes it). Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateInvKeep.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).

Definition span (s : deflate_state) : Z := ds_strstart s - ds_block_start s.
Definition ain (s : deflate_state) : Z := cs_avail_in (ds_strm s).
Definition phi (s : deflate_state) : Z := span s + ds_lookahead s + ain s.

(** [PFE x y]: y keeps x's strstart, block_start, lookahead and avail_in *)
Definition PFE (x y : deflate_state) : Prop :=
  ds_strstart y = ds_strstart x /\ ds_block_start y = ds_block_start x /\ ds_lookahead y = ds_lookahead x
  /\ ain y = ain x.

Lemma PFE_refl : forall x, PFE x x.
Proof. intros x. unfold PFE. repeat split. Qed.
Lemma PFE_trans : forall x y z, PFE x y -> PFE y z -> PFE x z.
Proof. unfold PFE. intros x y z (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4). repeat split; congruence. Qed.
Lemma PFE_kp : forall y z, kproj y = kproj z -> PFE z y.
Proof.
  intros y z K. unfold PFE, ain.
  rewrite (kp_strstart _ _ K), (kp_block_start _ _ K), (kp_lookahead _ _ K), (kp_strm _ _ K). repeat split.
Qed.
Lemma PFE_phi : forall x y, PFE x y -> phi y = phi x /\ span y = span x.
Proof. unfold PFE, phi, span. intros x y (A1 & A2 & A3 & A4). rewrite A1, A2, A3, A4. split; reflexivity. Qed.

Lemma PFE_tally_lit : forall x c, PFE x (fst (tr_tally_lit x c)).
Proof.
  intros x c. eapply PFE_trans; [| apply PFE_kp, kp_tr_tally_lit]. unfold PFE, ain. destruct x; repeat split.
Qed.
Lemma PFE_tally_dist : forall x d l, PFE x (fst (tr_tally_dist x d l)).
Proof.
  intros x d l. eapply PFE_trans; [| apply PFE_kp, kp_tr_tally_dist]. unfold PFE, ain. destruct x; repeat split.
Qed.
Lemma PFE_flush_bits : forall x, PFE x (tr_flush_bits x).
Proof. intros x. apply PFE_kp, kp_tr_flush_bits. Qed.
Lemma PFE_tr_align : forall x, PFE x (tr_align x).
Proof. intros x. apply PFE_kp, kp_tr_align. Qed.
Lemma PFE_tr_stored_block : forall x b l t, PFE x (tr_stored_block x b l t).
Proof. intros. apply PFE_kp, kp_tr_stored_block. Qed.
Lemma PFE_tr_flush_block : forall x b l t, PFE x (tr_flush_block x b l t).
Proof.
  intros x b l t. eapply PFE_trans; [| apply PFE_kp, kp_tr_flush_block].
  unfold PFE, ain. destruct x; cbn; repeat split.
Qed.

Lemma PFE_flush_pending : forall x, PFE x (flush_pending x).
Proof.
  intros x. unfold flush_pending. cbv zeta.
  pose proof (PFE_flush_bits x) as B. remember (tr_flush_bits x) as t eqn:Et. clear Et.
  eapply PFE_trans; [exact B |]. unfold PFE, ain.
  repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end);
    cbn [ds_strstart ds_block_start ds_lookahead ds_strm set_pending_out set_strm set_pending cs_avail_in cset_avail_out
         cset_total_out cs_emit]; repeat split.
Qed.

Lemma PFE_insert_string : forall x c, PFE x (fst (insert_string x c)).
Proof. intros x c. unfold insert_string. cbv zeta. unfold PFE, ain. destruct x; repeat split. Qed.

(** longest_match's loop moves match_start only (BoundInv.longest_match_loop_shape, copied: BoundInv sits on the
    DeflInv chain A1 re-encodes) *)
Lemma sms_idem : forall s a b, set_match_start (set_match_start s a) b = set_match_start s b.
Proof. intros s a b. destruct s; reflexivity. Qed.
Lemma sms_self : forall s, set_match_start s (ds_match_start s) = s.
Proof. intros s. destruct s; reflexivity. Qed.

Lemma lm_loop_shape : forall f s cur ch bl nice limit se1 se,
  exists v bl', longest_match_loop f s cur ch bl nice limit se1 se = (set_match_start s v, bl').
Proof.
  induction f as [|f IH]; intros s cur ch bl nice limit se1 se.
  - exists (ds_match_start s), bl. cbn. rewrite sms_self. reflexivity.
  - cbn [longest_match_loop].
    assert (B : exists v bl1 a b c d cont,
               longest_match_body s cur ch bl nice limit se1 se = (set_match_start s v, bl1, a, b, c, d, cont)).
    { unfold longest_match_body.
      repeat match goal with |- context [if ?c then _ else _] => let b := fresh "b" in destruct c eqn:b; clear b end;
        first [ do 7 eexists; rewrite sms_self; reflexivity | do 7 eexists; reflexivity ]. }
    destruct B as (v & bl1 & a & b & c & d & cont & E). rewrite E.
    destruct cont.
    + destruct (IH (set_match_start s v) c d bl1 nice limit a b) as (v' & bl' & E'). rewrite E', sms_idem. eauto.
    + eauto.
Qed.

Lemma lm_shape : forall x c, exists v, fst (longest_match x c) = set_match_start x v.
Proof.
  intros x c. unfold longest_match.
  match goal with |- context [lm_trips ?m x c ?a ?b ?d ?e ?f ?g] => destruct (lm_trips_loop m x c a b d e f g) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?f x c ?ch ?bl ?nm ?lim ?e1 ?e2] =>
    destruct (lm_loop_shape f x c ch bl nm lim e1 e2) as (v & bl' & E); rewrite E end.
  destruct (bl' <=? ds_lookahead (set_match_start x v)); exists v; reflexivity.
Qed.

(** longest_match only moves match_start, and its length is at most the lookahead *)
Lemma lm_facts : forall x c, PFE x (fst (longest_match x c)) /\ snd (longest_match x c) <= ds_lookahead x.
Proof.
  intros x c. unfold longest_match.
  match goal with |- context [lm_trips ?m x c ?a ?b ?d ?e ?f ?g] => destruct (lm_trips_loop m x c a b d e f g) as [?fuel ->] end.
  match goal with |- context [longest_match_loop ?f x c ?ch ?bl ?nm ?lim ?e1 ?e2] =>
    destruct (lm_loop_shape f x c ch bl nm lim e1 e2) as (v & bl' & E); rewrite E end.
  assert (L : ds_lookahead (set_match_start x v) = ds_lookahead x) by (destruct x; reflexivity).
  assert (P : PFE x (set_match_start x v)) by (unfold PFE, ain; destruct x; repeat split).
  destruct (Z.leb_spec bl' (ds_lookahead (set_match_start x v))); cbn [fst snd]; rewrite L in *; split; auto; lia.
Qed.

(** read_buf moves exactly its result from avail_in, and touches none of the other three *)
Lemma rb_facts : forall x d n,
  ds_strstart (fst (read_buf x d n)) = ds_strstart x /\ ds_block_start (fst (read_buf x d n)) = ds_block_start x
  /\ ds_lookahead (fst (read_buf x d n)) = ds_lookahead x /\ ain (fst (read_buf x d n)) = ain x - snd (read_buf x d n).
Proof.
  intros x d n. unfold read_buf, ain. cbv zeta.
  destruct (_ =? 0); [cbn [fst snd]; repeat split; lia |].
  destruct d; cbv beta iota;
  repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end);
  cbn [fst snd ds_strstart ds_block_start ds_lookahead ds_strm set_strm set_window cs_avail_in cset_avail_in
       cset_next_in cset_total_in cset_adler cs_emit]; repeat split; lia.
Qed.

(** fill_window: the span is kept, and lookahead + avail_in is kept *)
Definition FWK (x y : deflate_state) : Prop :=
  span y = span x /\ ds_lookahead y + ain y = ds_lookahead x + ain x.

Lemma FWK_trans : forall x y z, FWK x y -> FWK y z -> FWK x z.
Proof. unfold FWK. intros x y z (A1 & A2) (B1 & B2). split; lia. Qed.
Lemma FWK_PFE : forall x y, PFE x y -> FWK x y.
Proof. unfold FWK, PFE, span. intros x y (A1 & A2 & A3 & A4). rewrite A1, A2, A3, A4. split; reflexivity. Qed.

Lemma PFE_fw_insert : forall f x str, PFE x (fill_window_insert f x str).
Proof.
  induction f as [|f IH]; intros x str; [apply PFE_refl |]. cbn [fill_window_insert].
  destruct (negb _); [| apply PFE_refl]. cbv zeta.
  match goal with |- context [if ?b then ?y else fill_window_insert f ?y _] =>
    assert (P : PFE x y) by (unfold PFE, ain; destruct x; repeat split); destruct b; [exact P |]
  end.
  eapply PFE_trans; [exact P | apply IH].
Qed.

Lemma FWK_fw_body : forall x w, FWK x (fst (fill_window_body x w)).
Proof.
  intros x w. unfold fill_window_body. cbv zeta.
  match goal with |- context [match ?e with pair _ _ => _ end] =>
    lazymatch e with
    | (if _ then _ else _) =>
        assert (S : FWK x (fst e)) by (ifs; cbn [fst]; unfold FWK, span, ain; destruct x; cbn; split; lia);
        destruct e as [x1 more]; cbn [fst] in S
    end
  end.
  cbv beta iota. destruct (_ =? 0); cbv beta iota; [exact S |].
  eapply FWK_trans; [exact S |].
  pose proof (rb_facts x1 (RB_window (ds_strstart x1 + ds_lookahead x1)) more) as R.
  destruct (read_buf x1 _ more) as [x2 n]. cbn [fst snd] in R |- *. destruct R as (R1 & R2 & R3 & R4).
  remember (set_lookahead x2 (ds_lookahead x2 + n)) as x3 eqn:E3.
  assert (P : FWK x1 x3) by (subst x3; unfold FWK, span, ain in *; destruct x2; cbn in *; split; lia).
  clear E3. destruct (_ <=? _); [| exact P].
  eapply FWK_trans; [exact P |]. apply FWK_PFE. eapply PFE_trans; [| apply PFE_fw_insert].
  unfold PFE, ain. destruct x3; repeat split.
Qed.

Lemma FWK_fw_loop : forall f x w, FWK x (fill_window_loop f x w).
Proof.
  induction f as [|f IH]; intros x w; [apply FWK_PFE, PFE_refl |]. cbn [fill_window_loop].
  pose proof (FWK_fw_body x w) as B. destruct (fill_window_body x w) as [x1 brk]. cbn [fst] in B.
  destruct brk; [exact B |]. destruct (_ && _); [eapply FWK_trans; [exact B | apply IH] | exact B].
Qed.

Lemma PFE_fw_high : forall x, PFE x (fill_window_high x).
Proof.
  intros x. unfold fill_window_high. cbv zeta.
  repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end);
    unfold PFE, ain; destruct x; repeat split.
Qed.

Lemma FWK_fill_window : forall x, FWK x (fill_window x).
Proof.
  intros x. unfold fill_window. cbv zeta. eapply FWK_trans; [apply FWK_fw_loop | apply FWK_PFE, PFE_fw_high].
Qed.

(** the flushes: block_start := strstart, the rest kept *)
Definition FLK (x y : deflate_state) : Prop :=
  ds_strstart y = ds_strstart x /\ ds_block_start y = ds_strstart x /\ ds_lookahead y = ds_lookahead x /\ ain y = ain x.

Lemma FLK_fbo : forall x l, FLK x (flush_block_only x l).
Proof.
  intros x l. unfold flush_block_only. cbv zeta.
  pose proof (PFE_tr_flush_block x
    (if 0 <=? ds_block_start x then Some (wrap32 (ds_block_start x)) else None)
    (wrap64 (ds_strstart x - ds_block_start x)) l) as T.
  revert T. generalize (tr_flush_block x
    (if 0 <=? ds_block_start x then Some (wrap32 (ds_block_start x)) else None)
    (wrap64 (ds_strstart x - ds_block_start x)) l). intros t T.
  pose proof (PFE_flush_pending (set_block_start t (ds_strstart t))) as P.
  revert P. generalize (flush_pending (set_block_start t (ds_strstart t))). intros u P.
  unfold FLK, PFE, ain in *. destruct T as (T1 & T2 & T3 & T4). destruct P as (P1 & P2 & P3 & P4).
  destruct t; cbn in *. repeat split; congruence.
Qed.

Lemma FLK_fb : forall x l, FLK x (fst (flush_block x l)).
Proof. intros x l. unfold flush_block. cbv zeta. destruct (_ =? 0); apply FLK_fbo. Qed.

(** a flush from a state with a nonnegative span: phi falls by the span, the span is 0 *)
Lemma FLK_phi : forall x y, FLK x y -> 0 <= span x -> phi y <= phi x /\ span y = 0.
Proof. unfold FLK, phi, span. intros x y (A1 & A2 & A3 & A4) S. rewrite A1, A2, A3, A4. split; lia. Qed.

Lemma tail_facts : forall x f, 0 <= span x ->
  phi (fst (deflate_tail x f)) <= phi x /\ 0 <= span (fst (deflate_tail x f)).
Proof.
  intros x f S. unfold deflate_tail.
  destruct (f =? Z_FINISH).
  - pose proof (FLK_phi _ _ (FLK_fb x 1) S) as (P & Q).
    (* zlib 1.4 (                 ; p5's DeflateBlk.deflate_tail): the Z_FINISH branch has the new
       `if pending <> 0 || wrap <> 0 then (s, bs) else (s, finish_done)`; both sides keep the state *)
    destruct (flush_block x 1) as [y [b|]]; cbn [fst] in *;
      try (match goal with |- context [if ?c then _ else _] => destruct c end; cbn [fst]); lia.
  - destruct (negb _); cbv beta iota.
    + pose proof (FLK_phi _ _ (FLK_fb x 0) S) as (P & Q).
      destruct (flush_block x 0) as [y [b|]]; cbn [fst] in *; lia.
    + cbn [fst]. lia.
Qed.
