(*              (C',           ): phi through the fast, rle and huff strategies. Each body takes the early fill_window
   (phi and the span kept), then one literal or one match (bytes move from lookahead to strstart: phi kept, the span
   grows), then maybe a flush (phi falls by the span, the span is 0). The loops and the tails follow. The only side
   fact is 0 <= span, which each step keeps. The body proofs walk the nested lets in evaluation order, naming each
   bound value once with its facts ([remember]), so no step re-reads a nested term. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdCpPrimU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac setters := cbn [fst snd ds_strstart ds_block_start ds_lookahead ds_strm ds_match_length ds_prev_length
  ds_match_available set_lookahead set_strstart set_block_start set_match_length set_match_start set_ins_h
  set_match_available set_prev_length set_prev_match set_insert set_sym_next set_matches set_window set_high_water
  set_head set_prev] in *.
Local Ltac fin := unfold PFE, FLK, FWK in *; unfold phi, span, ain in *; setters; lia.

(** [CP s r]: phi did not rise from s, and the span is nonnegative *)
Definition CP {A : Type} (s : deflate_state) (r : deflate_state * A) : Prop := phi (fst r) <= phi s /\ 0 <= span (fst r).

(** the head let only (cbv zeta would also substitute every later let, copying its bound term at each use) *)
Lemma CP_let : forall {A B : Type} (s : deflate_state) (v : A) (k : A -> deflate_state * B),
  CP s (k v) -> CP s (let x := v in k x).
Proof. intros A B s v k H. exact H. Qed.

Lemma ml_insert_string : forall x c, ds_match_length (fst (insert_string x c)) = ds_match_length x.
Proof. intros x c. unfold insert_string. cbv zeta. destruct x; reflexivity. Qed.
Lemma ml_tally_dist : forall x d l, ds_match_length (fst (tr_tally_dist x d l)) = ds_match_length x.
Proof. intros x d l. rewrite (kp_match_length _ _ (kp_tr_tally_dist x d l)). destruct x; reflexivity. Qed.

(** deflate_fast_insert with fuel = match_length: strstart moves by match_length, the rest kept *)
Lemma fast_insert_facts : forall n x, Z.of_nat n = ds_match_length x ->
  ds_strstart (deflate_fast_insert n x) = ds_strstart x + ds_match_length x
  /\ ds_block_start (deflate_fast_insert n x) = ds_block_start x
  /\ ds_lookahead (deflate_fast_insert n x) = ds_lookahead x /\ ain (deflate_fast_insert n x) = ain x.
Proof.
  induction n as [|n IH]; intros x E.
  - cbn. rewrite <- E. repeat split; lia.
  - cbn [deflate_fast_insert]. cbv zeta.
    remember (set_strstart x (ds_strstart x + 1)) as x1 eqn:E1.
    pose proof (PFE_insert_string x1 (ds_strstart x1)) as P. pose proof (ml_insert_string x1 (ds_strstart x1)) as M.
    destruct (insert_string x1 (ds_strstart x1)) as [x2 h]. cbn [fst] in P, M.
    remember (set_match_length x2 (ds_match_length x2 - 1)) as x3 eqn:E3.
    assert (F3 : ds_block_start x3 = ds_block_start x /\ ds_lookahead x3 = ds_lookahead x /\ ain x3 = ain x
                 /\ ds_strstart x3 = ds_strstart x + 1 /\ ds_match_length x3 = ds_match_length x - 1)
      by (subst x3 x1; unfold PFE, ain in *; destruct P as (P1 & P2 & P3 & P4); setters; repeat split; lia).
    clear E3 E1 P M. destruct F3 as (Q2 & Q3 & Q4 & Q5 & Q6).
    destruct (negb _) eqn:Z0.
    + destruct (IH x3 ltac:(lia)) as (R1 & R2 & R3 & R4). rewrite R1, R2, R3, R4. repeat split; lia.
    + apply negb_false_iff, Z.eqb_eq in Z0. repeat split; lia.
Qed.

(** ---------------- fast ---------------- *)
Lemma fast_body_cp : forall s f, 0 <= span s -> CP s (deflate_fast_body s f).
Proof.
  intros s f S0. unfold deflate_fast_body.
  lazymatch goal with |- CP s (match ?e with pair _ _ => _ end) =>
    assert (FA : phi (fst e) = phi s /\ span (fst e) = span s)
      by (destruct (_ <? _); cbv zeta;
          [ pose proof (FWK_fill_window s) as (F1 & F2); ifs; cbn [fst]; unfold phi in *; split; lia
          | cbn [fst]; split; reflexivity ]);
    revert FA; destruct e as [s0 early]; cbv beta iota delta [fst]; intros (FA1 & FA2)
  end.
  cbv beta iota. destruct early as [o|]; [unfold CP; cbn [fst]; lia |].
  lazymatch goal with |- CP s (match ?e with pair _ _ => _ end) =>
    assert (FB : PFE s0 (fst e)) by (destruct (_ <=? _); [apply PFE_insert_string | apply PFE_refl]);
    revert FB; destruct e as [s2 hh]; cbv beta iota delta [fst]; intros FB
  end.
  cbv beta iota zeta.
  (* destruct reduces the lets, so the match state is found by its shape and named once *)
  lazymatch goal with |- context [if negb (hh =? NIL) && ?c then ?a else s2] =>
    assert (FC : PFE s2 (if negb (hh =? NIL) && c then a else s2))
      by (ifs; [ destruct (lm_facts s2 hh) as (L1 & _); destruct (longest_match s2 hh) as [x ml]; cbn [fst] in L1;
                 eapply PFE_trans; [exact L1 | unfold PFE, ain; destruct x; repeat split]
               | apply PFE_refl ]);
    remember (if negb (hh =? NIL) && c then a else s2) as s3 eqn:E3; clear E3
  end.
  lazymatch goal with |- CP s (match ?e with pair _ _ => _ end) =>
    assert (FD : phi (fst e) = phi s3 /\ span s3 <= span (fst e));
    [ destruct (MIN_MATCH <=? ds_match_length s3) eqn:M; cbv beta iota;
      [ apply Z.leb_le in M; unfold MIN_MATCH in M;
        pose proof (PFE_tally_dist s3 (wrap32 (ds_strstart s3 - ds_match_start s3)) (ds_match_length s3 - MIN_MATCH)) as T;
        pose proof (ml_tally_dist s3 (wrap32 (ds_strstart s3 - ds_match_start s3)) (ds_match_length s3 - MIN_MATCH)) as TM;
        match goal with |- context [tr_tally_dist s3 ?a ?b] => destruct (tr_tally_dist s3 a b) as [t1 bf] end; cbn [fst] in T, TM; cbv beta iota zeta;
        remember (set_lookahead t1 (ds_lookahead t1 - ds_match_length t1)) as t2 eqn:E2;
        assert (F2 : ds_strstart t2 = ds_strstart s3 /\ ds_block_start t2 = ds_block_start s3
                     /\ ds_lookahead t2 = ds_lookahead s3 - ds_match_length s3 /\ ain t2 = ain s3
                     /\ ds_match_length t2 = ds_match_length s3)
          by (subst t2; unfold PFE, ain in *; setters; lia);
        clear E2 T; destruct F2 as (G1 & G2 & G3 & G4 & G5);
        destruct (_ && _); cbv beta iota zeta;
        [ remember (set_match_length t2 (ds_match_length t2 - 1)) as t3 eqn:E3;
          assert (F3 : PFE t2 t3 /\ ds_match_length t3 = ds_match_length s3 - 1)
            by (subst t3; unfold PFE, ain; setters; repeat split; lia);
          clear E3; destruct F3 as (F3 & F3m);
          destruct (fast_insert_facts (Z.to_nat (ds_match_length t3)) t3 ltac:(rewrite Z2Nat.id by lia; reflexivity))
            as (H1 & H2 & H3 & H4);
          revert H1 H2 H3 H4; generalize (deflate_fast_insert (Z.to_nat (ds_match_length t3)) t3); intros t4 H1 H2 H3 H4;
          fin
        | fin ]
      | apply Z.leb_gt in M;
        pose proof (PFE_tally_lit s3 (arr_get (ds_window s3) (ds_strstart s3))) as T;
        match goal with |- context [tr_tally_lit s3 ?a] => destruct (tr_tally_lit s3 a) as [t1 bf] end; cbn [fst] in T; cbv beta iota zeta; fin ]
    | revert FD; destruct e as [s4 bflush]; cbv beta iota delta [fst]; intros (FD1 & FD2) ]
  end.
  destruct bflush; cbv beta iota.
  - pose proof (FLK_fb s4 0) as L. destruct (flush_block s4 0) as [s5 r]. cbn [fst] in L.
    unfold PFE in FB, FC. pose proof (FLK_phi _ _ L ltac:(unfold span in *; lia)) as (L1 & L2).
    destruct r; unfold CP; cbn [fst]; unfold phi, span, ain in *; lia.
  - unfold CP; cbn [fst]. unfold PFE, phi, span, ain in *. lia.
Qed.

(** a loop of bodies that each keep CP keeps CP *)
Lemma loop_cp : forall (body : deflate_state -> Z -> deflate_state * loop_out),
  (forall s f, 0 <= span s -> CP s (body s f)) ->
  forall n s f, 0 <= span s ->
  CP s ((fix L (fuel : nat) (s : deflate_state) (flush : Z) {struct fuel} : deflate_state * option block_state :=
           match fuel with
           | O => (s, None)
           | S k => let '(s, o) := body s flush in
                    match o with LCont => L k s flush | LBreak => (s, None) | LRet bs => (s, Some bs) end
           end) n s f).
Proof.
  intros body B. induction n as [|n IH]; intros s f S0; [unfold CP; cbn [fst]; lia |].
  pose proof (B s f S0) as B1. destruct (body s f) as [s1 o]. unfold CP in B1; cbn [fst] in B1.
  destruct o as [| | b]; cbv beta iota.
  - destruct (IH s1 f (proj2 B1)) as (I1 & I2). unfold CP. lia.
  - unfold CP; cbn [fst]; lia.
  - unfold CP; cbn [fst]; lia.
Qed.

Lemma fast_loop_cp : forall n s f, 0 <= span s -> CP s (deflate_fast_loop n s f).
Proof. exact (loop_cp deflate_fast_body fast_body_cp). Qed.

(** after the loop: an insert reset and the tail *)
Lemma end_cp : forall s1 v f, 0 <= span s1 -> CP s1 (deflate_tail (set_insert s1 v) f).
Proof.
  intros s1 v f S1. assert (P : PFE s1 (set_insert s1 v)) by (unfold PFE, ain; destruct s1; repeat split).
  destruct (PFE_phi _ _ P) as (P1 & P2). destruct (tail_facts (set_insert s1 v) f ltac:(lia)) as (T1 & T2).
  unfold CP. lia.
Qed.

Lemma fast_cp : forall s f, 0 <= span s -> CP s (deflate_fast s f).
Proof.
  intros s f S0. unfold deflate_fast.
  pose proof (fast_loop_cp (lz_fuel s) s f S0) as L. destruct (deflate_fast_loop (lz_fuel s) s f) as [s1 r].
  unfold CP in L; cbn [fst] in L.
  destruct r as [b|]; cbv beta iota zeta; [unfold CP; cbn [fst]; lia |].
  destruct (end_cp s1 (if ds_strstart s1 <? MIN_MATCH - 1 then ds_strstart s1 else MIN_MATCH - 1) f (proj2 L)) as (E1 & E2).
  unfold CP. lia.
Qed.

(** ---------------- huff ---------------- *)
Lemma huff_body_cp : forall s f, 0 <= span s -> CP s (deflate_huff_body s f).
Proof.
  intros s f S0. unfold deflate_huff_body.
  lazymatch goal with |- CP s (match ?e with pair _ _ => _ end) =>
    assert (FA : phi (fst e) = phi s /\ span (fst e) = span s)
      by (destruct (_ =? 0); cbv zeta;
          [ pose proof (FWK_fill_window s) as (F1 & F2); ifs; cbn [fst]; unfold phi in *; split; lia
          | cbn [fst]; split; reflexivity ]);
    revert FA; destruct e as [s0 early]; cbv beta iota delta [fst]; intros (FA1 & FA2)
  end.
  cbv beta iota. destruct early as [o|]; [unfold CP; cbn [fst]; lia |].
  cbv zeta.
  pose proof (PFE_tally_lit (set_match_length s0 0) (arr_get (ds_window (set_match_length s0 0))
                (ds_strstart (set_match_length s0 0)))) as T.
  match goal with |- context [tr_tally_lit (set_match_length s0 0) ?a] => destruct (tr_tally_lit (set_match_length s0 0) a) as [t1 bf] end. cbn [fst] in T. cbv beta iota zeta.
  match goal with |- context [flush_block ?x 0] => remember x as t2 eqn:E2 end.
  assert (F2 : phi t2 = phi s /\ span t2 = span s + 1) by (subst t2; fin). clear E2 T.
  destruct bf; cbv beta iota.
  - pose proof (FLK_fb t2 0) as L. destruct (flush_block t2 0) as [s5 r]. cbn [fst] in L.
    pose proof (FLK_phi _ _ L ltac:(lia)) as (L1 & L2).
    destruct r; unfold CP; cbn [fst]; lia.
  - unfold CP; cbn [fst]. lia.
Qed.

Lemma huff_cp : forall s f, 0 <= span s -> CP s (deflate_huff s f).
Proof.
  intros s f S0. unfold deflate_huff.
  pose proof (loop_cp deflate_huff_body huff_body_cp (lz_fuel s) s f S0) as L.
  change (CP s (deflate_huff_loop (lz_fuel s) s f)) in L.
  destruct (deflate_huff_loop (lz_fuel s) s f) as [s1 r]. unfold CP in L; cbn [fst] in L.
  destruct r as [b|]; cbv beta iota zeta; [unfold CP; cbn [fst]; lia |].
  destruct (end_cp s1 0 f (proj2 L)) as (E1 & E2). unfold CP. lia.
Qed.

(** ---------------- rle ---------------- *)
Lemma rle_body_cp : forall s f, 0 <= span s -> CP s (deflate_rle_body s f).
Proof.
  intros s f S0. unfold deflate_rle_body.
  lazymatch goal with |- CP s (match ?e with pair _ _ => _ end) =>
    assert (FA : phi (fst e) = phi s /\ span (fst e) = span s)
      by (destruct (_ <=? _); cbv zeta;
          [ pose proof (FWK_fill_window s) as (F1 & F2); ifs; cbn [fst]; unfold phi in *; split; lia
          | cbn [fst]; split; reflexivity ]);
    revert FA; destruct e as [s0 early]; cbv beta iota delta [fst]; intros (FA1 & FA2)
  end.
  cbv beta iota. destruct early as [o|]; [unfold CP; cbn [fst]; lia |].
  cbv beta iota zeta.
  assert (FB : PFE s0 (set_match_length s0 0)) by (unfold PFE, ain; destruct s0; repeat split).
  remember (set_match_length s0 0) as s1 eqn:E1; clear E1.
  lazymatch goal with |- context [if (MIN_MATCH <=? ds_lookahead s1) && ?c then ?a else s1] =>
    assert (FC : PFE s1 (if (MIN_MATCH <=? ds_lookahead s1) && c then a else s1))
      by (ifs; [ cbv zeta; match goal with |- context [rle_cmpk ?k ?w ?p ?c] => destruct (rle_cmpk k w p c) as [sc ok] end; cbv beta iota zeta; ifs;
                 unfold PFE, ain; setters; repeat split
               | apply PFE_refl ]);
    remember (if (MIN_MATCH <=? ds_lookahead s1) && c then a else s1) as s3 eqn:E3; clear E3
  end.
  lazymatch goal with |- CP s (match ?e with pair _ _ => _ end) =>
    assert (FD : phi (fst e) = phi s3 /\ span s3 <= span (fst e));
    [ destruct (MIN_MATCH <=? ds_match_length s3) eqn:M; cbv beta iota;
      [ apply Z.leb_le in M; unfold MIN_MATCH in M;
        pose proof (PFE_tally_dist s3 1 (ds_match_length s3 - MIN_MATCH)) as T;
        pose proof (ml_tally_dist s3 1 (ds_match_length s3 - MIN_MATCH)) as TM;
        match goal with |- context [tr_tally_dist s3 ?a ?b] => destruct (tr_tally_dist s3 a b) as [t1 bf] end; cbn [fst] in T, TM; cbv beta iota zeta; fin
      | pose proof (PFE_tally_lit s3 (arr_get (ds_window s3) (ds_strstart s3))) as T;
        match goal with |- context [tr_tally_lit s3 ?a] => destruct (tr_tally_lit s3 a) as [t1 bf] end; cbn [fst] in T; cbv beta iota zeta; fin ]
    | revert FD; destruct e as [s4 bflush]; cbv beta iota delta [fst]; intros (FD1 & FD2) ]
  end.
  destruct bflush; cbv beta iota.
  - pose proof (FLK_fb s4 0) as L. destruct (flush_block s4 0) as [s5 r]. cbn [fst] in L.
    unfold PFE in FB, FC. pose proof (FLK_phi _ _ L ltac:(unfold span in *; lia)) as (L1 & L2).
    destruct r; unfold CP; cbn [fst]; unfold phi, span, ain in *; lia.
  - unfold CP; cbn [fst]. unfold PFE, phi, span, ain in *. lia.
Qed.

Lemma rle_cp : forall s f, 0 <= span s -> CP s (deflate_rle s f).
Proof.
  intros s f S0. unfold deflate_rle.
  pose proof (loop_cp deflate_rle_body rle_body_cp (lz_fuel s) s f S0) as L.
  change (CP s (deflate_rle_loop (lz_fuel s) s f)) in L.
  destruct (deflate_rle_loop (lz_fuel s) s f) as [s1 r]. unfold CP in L; cbn [fst] in L.
  destruct r as [b|]; cbv beta iota zeta; [unfold CP; cbn [fst]; lia |].
  destruct (end_cp s1 0 f (proj2 L)) as (E1 & E2). unfold CP. lia.
Qed.
