(*              (ZBLK0,          ,           ): at a flush other than Z_NO_FLUSH, the compress functions of a nonzero
   level end with no symbols pending, except in one place. That place is the slow strategy's literal step: it returns
   need_more on a full output buffer right after a literal it did not flush. There, strstart has passed block_start.
   - fast / rle / huff: every return is a flush_block (init_block empties the symbols) or the tail, which flushes any
     symbols left (sym_next r = 0). The early need_more is a Z_NO_FLUSH return only.
   - slow: sym_next r = 0, or need_more with block_start < strstart. The span is tracked as in ZdCpSlowU, without the
     run invariant: the span reads strstart and block_start only.
   Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateInvKeep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdCpPrimU ZdCpLzU ZdCpSlowU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac setters := cbn [fst snd ds_strstart ds_block_start ds_lookahead ds_strm ds_match_length ds_prev_length
  ds_match_available ds_level ds_strategy ds_sym_next set_lookahead set_strstart set_block_start set_match_length
  set_match_start set_ins_h set_match_available set_prev_length set_prev_match set_insert set_sym_next set_matches
  set_window set_high_water set_head set_prev] in *.

(** ---------------- the flushes empty the symbols ---------------- *)
Lemma sn_fp : forall x, ds_sym_next (flush_pending x) = ds_sym_next x.
Proof.
  intros x. unfold flush_pending. cbv zeta.
  pose proof (kp_sym_next _ _ (kp_tr_flush_bits x)) as B. revert B. generalize (tr_flush_bits x). intros t B.
  rewrite <- B.
  repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end); reflexivity.
Qed.

Lemma sn_tf : forall x b l t, ds_sym_next (tr_flush_block x b l t) = 0.
Proof. intros x b l t. rewrite (kp_sym_next _ _ (kp_tr_flush_block x b l t)). reflexivity. Qed.

Lemma sn_fbo : forall x l, ds_sym_next (flush_block_only x l) = 0.
Proof.
  intros x l. unfold flush_block_only. cbv zeta. rewrite sn_fp.
  match goal with |- context [tr_flush_block x ?b ?n l] => exact (sn_tf x b n l) end.
Qed.

Lemma sn_fb : forall x l, ds_sym_next (fst (flush_block x l)) = 0.
Proof. intros x l. unfold flush_block. cbv zeta. destruct (_ =? 0); cbn [fst]; apply sn_fbo. Qed.

Lemma sn_tail : forall x f, ds_sym_next (fst (deflate_tail x f)) = 0.
Proof.
  intros x f. unfold deflate_tail.
  destruct (f =? Z_FINISH).
  - (* zlib 1.4 (                 ): p5's deflate_tail tests pending / wrap in the Some case; both arms keep the state *)
    pose proof (sn_fb x 1) as E. destruct (flush_block x 1) as [y [b|]]; [destruct (negb _ || negb _)|]; exact E.
  - destruct (negb (ds_sym_next x =? 0)) eqn:N; cbv beta iota.
    + pose proof (sn_fb x 0) as E. destruct (flush_block x 0) as [y [b|]]; exact E.
    + cbn [fst]. apply negb_false_iff, Z.eqb_eq in N. exact N.
Qed.

(** ---------------- fast / rle / huff: every return flushed ---------------- *)

(** the early fill_window's need_more is a Z_NO_FLUSH return (rewritten away first, so its [&& false] reduces); the
    ifs and pairs are taken in order, and each flush_block is named with its sym_next fact before it is split *)
Local Ltac zb_go := repeat (cbv beta iota zeta; match goal with
  | |- context [flush_block ?x 0] =>
      let E := fresh "E" in pose proof (sn_fb x 0) as E; destruct (flush_block x 0) as [?y [?bb|]]
  | |- context [?c && false] => rewrite (andb_false_r c)
  | |- context [if ?c then _ else _] => lazymatch c with true => fail | false => fail | _ => destruct c end
  | |- context [match ?o with Some _ => _ | None => _ end] =>
      lazymatch o with Some _ => fail | None => fail | _ => destruct o end
  | |- context [match ?e with pair _ _ => _ end] =>
      lazymatch e with (_, _) => fail | _ => let a := fresh "a" in let b := fresh "b" in destruct e as [a b] end
  end).
Local Ltac zb_leaf := cbn [fst snd] in *; intros H; first [discriminate H | assumption].

Lemma fast_body_z : forall s f, f <> Z_NO_FLUSH -> forall b,
  snd (deflate_fast_body s f) = LRet b -> ds_sym_next (fst (deflate_fast_body s f)) = 0.
Proof.
  intros s f NF b. unfold deflate_fast_body. rewrite (proj2 (Z.eqb_neq f Z_NO_FLUSH) NF). zb_go; zb_leaf.
Qed.

Lemma rle_body_z : forall s f, f <> Z_NO_FLUSH -> forall b,
  snd (deflate_rle_body s f) = LRet b -> ds_sym_next (fst (deflate_rle_body s f)) = 0.
Proof.
  intros s f NF b. unfold deflate_rle_body. rewrite (proj2 (Z.eqb_neq f Z_NO_FLUSH) NF). zb_go; zb_leaf.
Qed.

Lemma huff_body_z : forall s f, f <> Z_NO_FLUSH -> forall b,
  snd (deflate_huff_body s f) = LRet b -> ds_sym_next (fst (deflate_huff_body s f)) = 0.
Proof.
  intros s f NF b. unfold deflate_huff_body. rewrite (proj2 (Z.eqb_neq f Z_NO_FLUSH) NF). zb_go; zb_leaf.
Qed.

(** [ZL r]: a loop that returned did so with no symbols *)
Definition ZL (r : deflate_state * option block_state) : Prop := forall b, snd r = Some b -> ds_sym_next (fst r) = 0.

Lemma loop_z : forall (body : deflate_state -> Z -> deflate_state * loop_out) f,
  (forall s b, snd (body s f) = LRet b -> ds_sym_next (fst (body s f)) = 0) ->
  forall n s,
  ZL ((fix L (fuel : nat) (s : deflate_state) (flush : Z) {struct fuel} : deflate_state * option block_state :=
         match fuel with
         | O => (s, None)
         | S k => let '(s, o) := body s flush in
                  match o with LCont => L k s flush | LBreak => (s, None) | LRet bs => (s, Some bs) end
         end) n s f).
Proof.
  intros body f B. induction n as [|n IH]; intros s.
  - unfold ZL. cbn [fst snd]. intros b H. discriminate H.
  - cbv beta iota. pose proof (B s) as B1. destruct (body s f) as [s1 o].
    destruct o as [| | bb]; cbv beta iota.
    + exact (IH s1).
    + unfold ZL. cbn [fst snd]. intros b H. discriminate H.
    + unfold ZL. cbn [fst snd] in *. intros b H. exact (B1 bb eq_refl).
Qed.

Lemma fast_zc : forall s f, f <> Z_NO_FLUSH -> ds_sym_next (fst (deflate_fast s f)) = 0.
Proof.
  intros s f NF. unfold deflate_fast.
  pose proof (loop_z deflate_fast_body f (fun s b => fast_body_z s f NF b) (lz_fuel s) s) as L.
  change (ZL (deflate_fast_loop (lz_fuel s) s f)) in L.
  destruct (deflate_fast_loop (lz_fuel s) s f) as [s1 [b|]]; cbv beta iota zeta.
  - exact (L b eq_refl).
  - apply sn_tail.
Qed.

Lemma rle_zc : forall s f, f <> Z_NO_FLUSH -> ds_sym_next (fst (deflate_rle s f)) = 0.
Proof.
  intros s f NF. unfold deflate_rle.
  pose proof (loop_z deflate_rle_body f (fun s b => rle_body_z s f NF b) (lz_fuel s) s) as L.
  change (ZL (deflate_rle_loop (lz_fuel s) s f)) in L.
  destruct (deflate_rle_loop (lz_fuel s) s f) as [s1 [b|]]; cbv beta iota zeta.
  - exact (L b eq_refl).
  - apply sn_tail.
Qed.

Lemma huff_zc : forall s f, f <> Z_NO_FLUSH -> ds_sym_next (fst (deflate_huff s f)) = 0.
Proof.
  intros s f NF. unfold deflate_huff.
  pose proof (loop_z deflate_huff_body f (fun s b => huff_body_z s f NF b) (lz_fuel s) s) as L.
  change (ZL (deflate_huff_loop (lz_fuel s) s f)) in L.
  destruct (deflate_huff_loop (lz_fuel s) s f) as [s1 [b|]]; cbv beta iota zeta.
  - exact (L b eq_refl).
  - apply sn_tail.
Qed.

(** ---------------- slow: the literal step's need_more has strstart past block_start ---------------- *)

(** [ZS r]: the span stays nonnegative, and a return has no symbols, or is need_more with a positive span *)
Definition ZS (r : deflate_state * loop_out) : Prop :=
  0 <= span (fst r)
  /\ (forall b, snd r = LRet b -> ds_sym_next (fst r) = 0 \/ (b = need_more /\ 0 < span (fst r))).

Lemma slow_body_zs : forall s f, f <> Z_NO_FLUSH -> 0 <= span s -> ZS (deflate_slow_body s f).
Proof.
  intros s f NF S0. unfold deflate_slow_body. rewrite (proj2 (Z.eqb_neq f Z_NO_FLUSH) NF).
  lazymatch goal with |- ZS (match ?e with pair _ _ => _ end) =>
    assert (FA : span (fst e) = span s /\ (forall b, snd e <> Some (LRet b)));
    [ destruct (ds_lookahead s <? MIN_LOOKAHEAD); cbv zeta;
      [ pose proof (FWK_fill_window s) as (F1 & _); rewrite andb_false_r; cbv beta iota;
        destruct (_ =? 0); cbn [fst snd]; (split; [exact F1 | intros b' H; discriminate H])
      | cbn [fst snd]; split; [reflexivity | intros b' H; discriminate H] ]
    | revert FA; destruct e as [s0 early]; cbv beta iota delta [fst snd]; intros (FA1 & FA2) ]
  end.
  cbv beta iota. destruct early as [o|].
  { unfold ZS. cbn [fst snd]. split; [lia |]. intros b' H. exfalso. apply (FA2 b'). rewrite H. reflexivity. }
  cbv beta iota.
  lazymatch goal with |- ZS (match ?e with pair _ _ => _ end) =>
    assert (FB : PFE s0 (fst e)) by (destruct (_ <=? _); [apply PFE_insert_string | apply PFE_refl]);
    revert FB; destruct e as [s2 hh]; cbv beta iota delta [fst]; intros FB
  end.
  cbv beta iota zeta.
  lazymatch goal with |- context [set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) ?a) ?b] =>
    assert (FC : PFE s2 (set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) a) b))
      by (unfold PFE, ain; setters; repeat split);
    remember (set_match_length (set_prev_match (set_prev_length s2 (ds_match_length s2)) a) b) as s3 eqn:E3;
    clear E3
  end.
  lazymatch goal with |- context [if ?c then ?a else s3] =>
    assert (FD : PFE s3 (if c then a else s3))
      by (ifs; [ destruct (lm_shape s3 hh) as (v & EV); destruct (longest_match s3 hh) as [x ml];
                 cbn [fst] in EV; subst x; cbv beta iota zeta; ifs;
                 unfold PFE, ain; setters; repeat split
               | apply PFE_refl ]);
    remember (if c then a else s3) as s4 eqn:E4; clear E4
  end.
  unfold PFE in FB, FC, FD.
  assert (S4 : 0 <= span s4) by (unfold span in *; lia).
  (* the three steps *)
  destruct ((MIN_MATCH <=? ds_prev_length s4) && (ds_match_length s4 <=? ds_prev_length s4)) eqn:MB.
  - (* a match: its flush empties the symbols *)
    apply andb_true_iff in MB as (MB1 & _). apply Z.leb_le in MB1. unfold MIN_MATCH in MB1.
    cbv zeta.
    pose proof (PFE_tally_dist s4 (wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)) (ds_prev_length s4 - MIN_MATCH)) as T.
    pose proof (pl_tally_dist s4 (wrap32 (ds_strstart s4 - 1 - ds_prev_match s4)) (ds_prev_length s4 - MIN_MATCH)) as TP.
    match goal with |- context [tr_tally_dist s4 ?a ?b] => destruct (tr_tally_dist s4 a b) as [t1 bf] end;
      cbn [fst] in T, TP; cbv beta iota zeta.
    unfold PFE in T.
    match goal with |- context [deflate_slow_insert _ ?x ?mi] =>
      remember x as t2 eqn:E2; remember mi as m2 eqn:EM end.
    assert (F2 : ds_strstart t2 = ds_strstart s4 /\ ds_block_start t2 = ds_block_start s4
                 /\ ds_prev_length t2 = ds_prev_length s4 - 2)
      by (subst t2; unfold ain in *; setters; lia).
    clear E2 EM. destruct F2 as (G1 & G2 & G5).
    destruct (slow_insert_facts (Z.to_nat (ds_prev_length t2)) t2 m2 ltac:(rewrite Z2Nat.id by lia; reflexivity))
      as (H1 & H2 & _ & _).
    revert H1 H2. generalize (deflate_slow_insert (Z.to_nat (ds_prev_length t2)) t2 m2). intros t3 H1 H2.
    match goal with |- context [flush_block ?x 0] => remember x as t4 eqn:E4 end.
    assert (F4 : span t4 = span s4 + (ds_prev_length s4 - 1)) by (subst t4; unfold span in *; setters; lia).
    clear E4.
    destruct bf; cbv beta iota.
    + pose proof (FLK_fb t4 0) as LF. pose proof (sn_fb t4 0) as SN.
      destruct (flush_block t4 0) as [t5 r]. cbn [fst] in LF, SN. unfold FLK in LF.
      destruct r as [b|]; unfold ZS; cbn [fst snd]; unfold span in *;
        (split; [lia | intros b' H; first [discriminate H | left; exact SN]]).
    + unfold ZS; cbn [fst snd]. unfold span in *. split; [lia | intros b' H; discriminate H].
  - destruct (negb (ds_match_available s4 =? 0)); cbv beta iota zeta.
    + (* a literal: flushed (no symbols), or not (strstart moves past block_start) *)
      pose proof (PFE_tally_lit s4 (arr_get (ds_window s4) (ds_strstart s4 - 1))) as T.
      match goal with |- context [tr_tally_lit s4 ?a] => destruct (tr_tally_lit s4 a) as [t1 bf] end;
        cbn [fst] in T; cbv beta iota zeta. unfold PFE in T.
      assert (FF : 0 <= span (if bf then flush_block_only t1 0 else t1)).
      { destruct bf.
        - pose proof (FLK_fbo t1 0) as LF. unfold FLK in LF. unfold span. lia.
        - unfold span in *. lia. }
      remember (if bf then flush_block_only t1 0 else t1) as t2 eqn:E2. clear E2.
      destruct (cs_avail_out _ =? 0); unfold ZS; cbn [fst snd]; unfold span in *; setters.
      * split; [lia |]. intros b' H. injection H as E. subst b'. right. split; [reflexivity | lia].
      * split; [lia | intros b' H; discriminate H].
    + (* the lazy step: no return *)
      unfold ZS; cbn [fst snd]. unfold span in *. setters. split; [lia | intros b' H; discriminate H].
Qed.

(** [ZSL r]: the loop's form of ZS *)
Definition ZSL (r : deflate_state * option block_state) : Prop :=
  0 <= span (fst r)
  /\ (forall b, snd r = Some b -> ds_sym_next (fst r) = 0 \/ (b = need_more /\ 0 < span (fst r))).

Lemma slow_loop_zs : forall n s f, f <> Z_NO_FLUSH -> 0 <= span s -> ZSL (deflate_slow_loop n s f).
Proof.
  induction n as [|n IH]; intros s f NF S0.
  { unfold ZSL. cbn [fst snd deflate_slow_loop]. split; [exact S0 | intros b H; discriminate H]. }
  cbn [deflate_slow_loop].
  pose proof (slow_body_zs s f NF S0) as B.
  destruct (deflate_slow_body s f) as [s1 o]. destruct B as (B1 & B2). cbn [fst snd] in B1, B2.
  destruct o as [| | b]; cbv beta iota.
  - exact (IH s1 f NF B1).
  - unfold ZSL; cbn [fst snd]. split; [exact B1 | intros b H; discriminate H].
  - unfold ZSL; cbn [fst snd]. split; [exact B1 |]. intros b' H. injection H as E. subst b'. exact (B2 b eq_refl).
Qed.

Lemma slow_zc : forall s f, f <> Z_NO_FLUSH -> 0 <= span s ->
  ds_sym_next (fst (deflate_slow s f)) = 0
  \/ (snd (deflate_slow s f) = need_more /\ 0 < span (fst (deflate_slow s f))).
Proof.
  intros s f NF S0. unfold deflate_slow.
  pose proof (slow_loop_zs (lz_fuel s) s f NF S0) as (L1 & L2).
  destruct (deflate_slow_loop (lz_fuel s) s f) as [s1 [b|]]; cbn [fst snd] in L1, L2; cbv beta iota zeta.
  - cbn [fst snd]. destruct (L2 b eq_refl) as [A | (A & C)]; [left; exact A | right; split; [exact A | exact C]].
  - left. apply sn_tail.
Qed.

(** ---------------- the compress function at a nonzero level ---------------- *)
Theorem cfunc_z : forall s f, f <> Z_NO_FLUSH -> ds_level s <> 0 -> 0 <= span s ->
  ds_sym_next (fst (run_compress_func s f)) = 0
  \/ (snd (run_compress_func s f) = need_more /\ 0 < span (fst (run_compress_func s f))).
Proof.
  intros s f NF L0 S0. unfold run_compress_func. rewrite (proj2 (Z.eqb_neq _ _) L0). cbv beta iota.
  destruct (ds_strategy s =? Z_HUFFMAN_ONLY); cbv beta iota; [left; apply huff_zc; exact NF |].
  destruct (ds_strategy s =? Z_RLE); cbv beta iota; [left; apply rle_zc; exact NF |].
  destruct (ds_level s <=? 3); cbv beta iota; [left; apply fast_zc; exact NF |].
  apply slow_zc; assumption.
Qed.
