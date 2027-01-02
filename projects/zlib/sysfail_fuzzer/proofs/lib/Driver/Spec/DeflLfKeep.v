(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateSetters Trees DeflateLz DeflateBlk
  Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInvKeep DeflInvFw DeflInvStep RefDeflateHdr4 RefDeflateHdr5
  RefDeflStored6 RefDeflStored9.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Ltac lf_set := rewrite ?last_flush_set_gzindex, ?last_flush_set_sym_next, ?last_flush_set_matches,
  ?last_flush_set_static_len, ?last_flush_set_opt_len, ?last_flush_set_insert, ?last_flush_set_block_start,
  ?last_flush_set_high_water, ?last_flush_set_match_available, ?last_flush_set_prev_match,
  ?last_flush_set_prev_length, ?last_flush_set_match_start, ?last_flush_set_match_length, ?last_flush_set_bi_buf,
  ?last_flush_set_status, ?last_flush_set_lookahead, ?last_flush_set_strstart, ?last_flush_set_ins_h,
  ?last_flush_set_pending_out, ?last_flush_set_wrap, ?last_flush_set_bi_valid, ?last_flush_set_pending,
  ?last_flush_set_prev, ?last_flush_set_head, ?last_flush_set_pending_buf, ?last_flush_set_strm,
  ?last_flush_set_window, ?last_flush_put_byte.

 
Lemma lf_flush_pending : forall s, ds_last_flush (flush_pending s) = ds_last_flush s.
Proof. intros s. destruct (RefDeflateHdr4.flush_pending_keeps s) as (_ & _ & _ & _ & _ & _ & L & _). exact L. Qed.

Lemma lf_fill_window : forall s, ds_last_flush (fill_window s) = ds_last_flush s.
Proof. intros s. apply DeflInvFw.fw_last_flush. apply DeflInvFw.fwz_fill_window. Qed.

Lemma lf_tally_lit : forall s c, ds_last_flush (fst (tr_tally_lit s c)) = ds_last_flush s.
Proof.
  intros s c. rewrite (DeflateInvKeep.kp_last_flush _ _ (DeflateInvKeep.kp_tr_tally_lit s c)).
  apply last_flush_set_sym_next.
Qed.

Lemma lf_tally_dist : forall s d l, ds_last_flush (fst (tr_tally_dist s d l)) = ds_last_flush s.
Proof.
  intros s d l. rewrite (DeflateInvKeep.kp_last_flush _ _ (DeflateInvKeep.kp_tr_tally_dist s d l)).
  apply last_flush_set_sym_next.
Qed.

Lemma lf_tr_flush_block : forall s buf len last, ds_last_flush (tr_flush_block s buf len last) = ds_last_flush s.
Proof.
  intros s buf len last. rewrite (DeflateInvKeep.kp_last_flush _ _ (DeflateInvKeep.kp_tr_flush_block s buf len last)).
  lf_set. reflexivity.
Qed.

Lemma lf_tr_stored_block : forall s buf len last, ds_last_flush (tr_stored_block s buf len last) = ds_last_flush s.
Proof.
  intros s buf len last. apply DeflateInvKeep.ep_last_flush. apply DeflateInvKeep.ep_tr_stored_block.
Qed.

Lemma lf_fbo : forall s last, ds_last_flush (flush_block_only s last) = ds_last_flush s.
Proof.
  intros s last. unfold flush_block_only. cbv zeta.
  rewrite lf_flush_pending, last_flush_set_block_start, lf_tr_flush_block. reflexivity.
Qed.

Lemma lf_flush_block : forall s last, ds_last_flush (fst (flush_block s last)) = ds_last_flush s.
Proof. intros s last. unfold flush_block. cbv zeta. destruct (_ =? 0); cbn [fst]; apply lf_fbo. Qed.

Lemma lf_insert_string : forall s str, ds_last_flush (fst (insert_string s str)) = ds_last_flush s.
Proof.
  intros s str. pose proof (DeflInvStep.insert_string_fields s str) as F.
  destruct (insert_string s str) as [s' hh]. cbn [fst]. cbv zeta in F.
  destruct F as (_ & _ & _ & _ & K & _).
  pose proof (DeflateInvKeep.kp_last_flush _ _ K) as L. lf_set. rewrite ?last_flush_set_head, ?last_flush_set_prev,
    ?last_flush_set_ins_h in L. exact L.
Qed.

Lemma lf_read_buf : forall s dst size, ds_last_flush (fst (read_buf s dst size)) = ds_last_flush s.
Proof.
  intros s dst size. unfold read_buf. cbv zeta.
  destruct (_ =? 0); [reflexivity|]. destruct dst; cbn [fst]; lf_set; reflexivity.
Qed.

Lemma lf_lm_body : forall s cm cl bl nm lim e1 e2,
  ds_last_flush (fst (fst (fst (fst (fst (fst (longest_match_body s cm cl bl nm lim e1 e2))))))) = ds_last_flush s.
Proof.
  intros. unfold longest_match_body. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    cbn [fst]; lf_set; reflexivity.
Qed.

Lemma lf_lm_loop : forall fuel s cm cl bl nm lim e1 e2,
  ds_last_flush (fst (longest_match_loop fuel s cm cl bl nm lim e1 e2)) = ds_last_flush s.
Proof.
  intros fuel. induction fuel as [|f IH]; intros; [reflexivity|].
  cbn [longest_match_loop].
  pose proof (lf_lm_body s cm cl bl nm lim e1 e2) as B.
  destruct (longest_match_body s cm cl bl nm lim e1 e2) as [[[[[[s1 b1] x1] x2] c1] l1] cont].
  cbn [fst] in B. destruct cont; [rewrite IH; exact B | exact B].
Qed.

Lemma lf_longest_match : forall s cm, ds_last_flush (fst (longest_match s cm)) = ds_last_flush s.
Proof.
  intros s cm. unfold longest_match. cbv zeta. rewrite lm_trips_fuel.
  match goal with |- context [longest_match_loop ?f ?s0 ?a ?b ?c ?d ?e ?g ?h] =>
    pose proof (lf_lm_loop f s0 a b c d e g h) as L; destruct (longest_match_loop f s0 a b c d e g h) as [s1 bl] end.
  cbn [fst] in L. destruct (_ <=? _); exact L.
Qed.

Lemma lf_putShortMSB : forall s b, ds_last_flush (putShortMSB s b) = ds_last_flush s.
Proof. intros s b. unfold putShortMSB. rewrite !last_flush_put_byte. reflexivity. Qed.

 
Lemma lf_if : forall (b : bool) (x y : deflate_state),
  ds_last_flush (if b then x else y) = if b then ds_last_flush x else ds_last_flush y.
Proof. intros [] x y; reflexivity. Qed.

Lemma if_same_Z : forall (b : bool) (v : Z), (if b then v else v) = v.
Proof. intros [] v; reflexivity. Qed.

 
Ltac lf_rw := lf_set; rewrite ?lf_flush_pending, ?lf_fill_window, ?lf_tr_flush_block, ?lf_tr_stored_block, ?lf_fbo,
  ?lf_putShortMSB; lf_set.

 
Ltac lf_push := repeat (progress (rewrite ?lf_if; lf_rw; rewrite ?if_same_Z)).



Ltac lf_step :=
  match goal with
  | |- ds_last_flush (let x := ?v in @?b x) = ?r =>
      lazymatch type of v with
      | deflate_state =>
          let K := fresh "K" in
          assert (K : forall t, ds_last_flush (b t) = ds_last_flush t);
          [ let t := fresh "t" in intros t; cbv beta
          | change (ds_last_flush (b v) = r); rewrite (K v) ]
      | _ => change (ds_last_flush (b v) = r); cbv beta
      end
  | |- ds_last_flush (if ?c then _ else _) = _ => destruct c
  | |- _ => progress lf_rw
  end.
Ltac lf_auto := repeat lf_step; try reflexivity.

 
Ltac lf_gen :=
  repeat match goal with
         | |- context [?f ?s (if ?c then ?a else ?b)] =>
             match type of s with deflate_state => idtac end;
             match type of a with Z => idtac end;
             let v := fresh "v" in generalize (if c then a else b) as v; intros v
         end.

 
Ltac lf_split :=
  repeat (lf_gen; match goal with
  | |- context [if ?c then _ else _] => destruct c
  | |- context [rle_cmpk ?k ?w ?p ?sc] => destruct (rle_cmpk k w p sc) as [? []]
  | |- context [insert_string ?a ?b] =>
      let H := fresh "LF" in pose proof (lf_insert_string a b) as H; destruct (insert_string a b); cbn [fst] in H
  | |- context [longest_match ?a ?b] =>
      let H := fresh "LF" in pose proof (lf_longest_match a b) as H; destruct (longest_match a b); cbn [fst] in H
  | |- context [tr_tally_lit ?a ?b] =>
      let H := fresh "LF" in pose proof (lf_tally_lit a b) as H; destruct (tr_tally_lit a b); cbn [fst] in H
  | |- context [tr_tally_dist ?a ?b ?c] =>
      let H := fresh "LF" in pose proof (lf_tally_dist a b c) as H; destruct (tr_tally_dist a b c); cbn [fst] in H
  | |- context [flush_block ?a ?b] =>
      let H := fresh "LF" in pose proof (lf_flush_block a b) as H; destruct (flush_block a b) as [? [?|]]; cbn [fst] in H
  | |- context [read_buf ?a ?b ?c] =>
      let H := fresh "LF" in pose proof (lf_read_buf a b c) as H; destruct (read_buf a b c); cbn [fst] in H
  end; cbn beta iota zeta).

Ltac lf_close_with extra :=
  cbn [fst snd];
  repeat (progress (lf_rw; extra;
                    try (match goal with H : ds_last_flush ?x = _ |- context [ds_last_flush ?x] => rewrite H end)));
  reflexivity.
Ltac lf_close := lf_close_with idtac.

 
Lemma lf_tail : forall s flush, ds_last_flush (fst (deflate_tail s flush)) = ds_last_flush s.
Proof. intros s flush. unfold deflate_tail. lf_split; lf_close. Qed.

Lemma lf_fast_insert : forall fuel s, ds_last_flush (deflate_fast_insert fuel s) = ds_last_flush s.
Proof.
  intros fuel. induction fuel as [|f IH]; intros s; [reflexivity|].
  cbn [deflate_fast_insert]. lf_split; lf_close_with ltac:(rewrite ?IH).
Qed.

Lemma lf_slow_insert : forall fuel s mi, ds_last_flush (deflate_slow_insert fuel s mi) = ds_last_flush s.
Proof.
  intros fuel. induction fuel as [|f IH]; intros s mi; [reflexivity|].
  cbn [deflate_slow_insert]. lf_split; lf_close_with ltac:(rewrite ?IH).
Qed.

Ltac lf_ins := rewrite ?lf_fast_insert, ?lf_slow_insert.

 
Lemma lf_fast_body : forall s flush, ds_last_flush (fst (deflate_fast_body s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_fast_body. lf_split.
  1-20: lf_close_with lf_ins. 1-20: lf_close_with lf_ins. 1-20: lf_close_with lf_ins. all: lf_close_with lf_ins.
Qed.

Lemma lf_slow_body : forall s flush, ds_last_flush (fst (deflate_slow_body s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_slow_body. lf_split.
  1-20: lf_close_with lf_ins. 1-20: lf_close_with lf_ins. 1-20: lf_close_with lf_ins. 1-20: lf_close_with lf_ins.
  all: lf_close_with lf_ins.
Qed.

Lemma lf_rle_body : forall s flush, ds_last_flush (fst (deflate_rle_body s flush)) = ds_last_flush s.
Proof. intros s flush. unfold deflate_rle_body. lf_split; lf_close. Qed.

Lemma lf_huff_body : forall s flush, ds_last_flush (fst (deflate_huff_body s flush)) = ds_last_flush s.
Proof. intros s flush. unfold deflate_huff_body. lf_split; lf_close. Qed.

Lemma lf_fast_loop : forall fuel s flush, ds_last_flush (fst (deflate_fast_loop fuel s flush)) = ds_last_flush s.
Proof.
  intros fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
  cbn [deflate_fast_loop]. pose proof (lf_fast_body s flush) as B.
  destruct (deflate_fast_body s flush) as [s1 [| |bs]]; cbn [fst] in B |- *; [rewrite IH|..]; exact B.
Qed.

Lemma lf_slow_loop : forall fuel s flush, ds_last_flush (fst (deflate_slow_loop fuel s flush)) = ds_last_flush s.
Proof.
  intros fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
  cbn [deflate_slow_loop]. pose proof (lf_slow_body s flush) as B.
  destruct (deflate_slow_body s flush) as [s1 [| |bs]]; cbn [fst] in B |- *; [rewrite IH|..]; exact B.
Qed.

Lemma lf_rle_loop : forall fuel s flush, ds_last_flush (fst (deflate_rle_loop fuel s flush)) = ds_last_flush s.
Proof.
  intros fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
  cbn [deflate_rle_loop]. pose proof (lf_rle_body s flush) as B.
  destruct (deflate_rle_body s flush) as [s1 [| |bs]]; cbn [fst] in B |- *; [rewrite IH|..]; exact B.
Qed.

Lemma lf_huff_loop : forall fuel s flush, ds_last_flush (fst (deflate_huff_loop fuel s flush)) = ds_last_flush s.
Proof.
  intros fuel. induction fuel as [|f IH]; intros s flush; [reflexivity|].
  cbn [deflate_huff_loop]. pose proof (lf_huff_body s flush) as B.
  destruct (deflate_huff_body s flush) as [s1 [| |bs]]; cbn [fst] in B |- *; [rewrite IH|..]; exact B.
Qed.

Lemma lf_fast : forall s flush, ds_last_flush (fst (deflate_fast s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_fast.
  pose proof (lf_fast_loop (lz_fuel s) s flush) as L. destruct (deflate_fast_loop (lz_fuel s) s flush) as [s1 [bs|]].
  - cbn [fst] in L |- *. exact L.
  - cbn [fst] in L. cbv zeta. rewrite lf_tail, last_flush_set_insert. exact L.
Qed.

Lemma lf_slow : forall s flush, ds_last_flush (fst (deflate_slow s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_slow.
  pose proof (lf_slow_loop (lz_fuel s) s flush) as L. destruct (deflate_slow_loop (lz_fuel s) s flush) as [s1 [bs|]].
  - cbn [fst] in L |- *. exact L.
  - cbn [fst] in L. cbv zeta. rewrite lf_tail, last_flush_set_insert. lf_split; lf_close.
Qed.

Lemma lf_rle : forall s flush, ds_last_flush (fst (deflate_rle s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_rle.
  pose proof (lf_rle_loop (lz_fuel s) s flush) as L. destruct (deflate_rle_loop (lz_fuel s) s flush) as [s1 [bs|]].
  - cbn [fst] in L |- *. exact L.
  - cbn [fst] in L. cbv zeta. rewrite lf_tail, last_flush_set_insert. exact L.
Qed.

Lemma lf_huff : forall s flush, ds_last_flush (fst (deflate_huff s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_huff.
  pose proof (lf_huff_loop (lz_fuel s) s flush) as L. destruct (deflate_huff_loop (lz_fuel s) s flush) as [s1 [bs|]].
  - cbn [fst] in L |- *. exact L.
  - cbn [fst] in L. cbv zeta. rewrite lf_tail, last_flush_set_insert. exact L.
Qed.

 
Lemma lf_stored_body : forall s flush mb, ds_last_flush (fst (fst (deflate_stored_body s flush mb))) = ds_last_flush s.
Proof. intros s flush mb. unfold deflate_stored_body. lf_split; lf_close. Qed.

Lemma lf_stored_loop : forall fuel s flush mb, ds_last_flush (fst (deflate_stored_loop fuel s flush mb)) = ds_last_flush s.
Proof.
  intros fuel. induction fuel as [|f IH]; intros s flush mb; [reflexivity|].
  cbn [deflate_stored_loop]. pose proof (lf_stored_body s flush mb) as B.
  destruct (deflate_stored_body s flush mb) as [[s1 last] broke]. cbn [fst] in B.
  destruct broke; [exact B|]. destruct (last =? 0); [rewrite IH|]; exact B.
Qed.



Lemma lf_upd_big : forall s, ds_last_flush (RefDeflStored6.upd_big s) = ds_last_flush s.
Proof. intros s. unfold RefDeflStored6.upd_big. cbv zeta. lf_push. reflexivity. Qed.

Lemma lf_upd_slide : forall s, ds_last_flush (RefDeflStored6.upd_slide s) = ds_last_flush s.
Proof. intros s. unfold RefDeflStored6.upd_slide. cbv zeta. lf_push. reflexivity. Qed.

Lemma lf_upd_cp : forall s u, ds_last_flush (RefDeflStored6.upd_cp s u) = ds_last_flush s.
Proof. intros s u. unfold RefDeflStored6.upd_cp. cbv zeta. lf_push. reflexivity. Qed.

Lemma lf_stored_used : forall s used, ds_last_flush (deflate_stored_used s used) = ds_last_flush s.
Proof.
  intros s used. rewrite RefDeflStored9.ds_used_eq.
  unfold RefDeflStored9.used_post, RefDeflStored6.hwpost, RefDeflStored9.upd_used. cbv zeta.
  repeat (progress (rewrite ?lf_if; lf_rw; rewrite ?lf_upd_big, ?lf_upd_slide, ?lf_upd_cp; rewrite ?if_same_Z)).
  reflexivity.
Qed.

Lemma lf_stored_fin : forall s flush, ds_last_flush (fst (deflate_stored_fin s flush)) = ds_last_flush s.
Proof. intros s flush. unfold deflate_stored_fin. lf_split; lf_close. Qed.

Lemma lf_stored_slide : forall s have, ds_last_flush (fst (deflate_stored_slide s have)) = ds_last_flush s.
Proof. intros s have. unfold deflate_stored_slide. lf_split; lf_close. Qed.

Lemma lf_stored_mid : forall s flush, ds_last_flush (fst (deflate_stored_mid s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_stored_mid. cbv zeta.
  match goal with |- context [if ?c then deflate_stored_slide ?a ?b else _] =>
    pose proof (lf_stored_slide a b) as SL; destruct c; [destruct (deflate_stored_slide a b) as [s1 h1]|] end;
  cbn [fst] in *; cbn beta iota zeta; lf_split; lf_close_with ltac:(rewrite ?lf_stored_fin).
Qed.

Lemma lf_stored : forall s flush, ds_last_flush (fst (deflate_stored s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold deflate_stored. cbv zeta.
  match goal with |- context [deflate_stored_loop ?f ?s0 ?fl ?mb] =>
    pose proof (lf_stored_loop f s0 fl mb) as L; destruct (deflate_stored_loop f s0 fl mb) as [s1 last] end.
  cbn [fst] in L.
  destruct (negb (last =? 0)); cbn [fst]; [rewrite lf_stored_used; exact L|].
  destruct (_ && _ && _ && _); cbn [fst]; [rewrite lf_stored_used; exact L|].
  rewrite lf_stored_mid, lf_stored_used. exact L.
Qed.

 
Lemma lf_rcf : forall s flush, ds_last_flush (fst (run_compress_func s flush)) = ds_last_flush s.
Proof.
  intros s flush. unfold run_compress_func.
  destruct (ds_level s =? 0); [apply lf_stored|].
  destruct (ds_strategy s =? Z_HUFFMAN_ONLY); [apply lf_huff|].
  destruct (ds_strategy s =? Z_RLE); [apply lf_rle|].
  destruct (ds_level s <=? 3); [apply lf_fast | apply lf_slow].
Qed.

 
Lemma lf_zlib : forall s, snd (deflate_zlib_header s) = None -> ds_last_flush (fst (deflate_zlib_header s)) = ds_last_flush s.
Proof.
  intros s. unfold deflate_zlib_header. cbv zeta.
  match goal with |- context [if negb (ds_pending ?X =? 0) then _ else _] => destruct (negb (ds_pending X =? 0)) end;
    cbn [fst snd]; intros H; [discriminate H|]. lf_push. reflexivity.
Qed.

Lemma lf_gzip : forall s, snd (deflate_gzip_header s) = None -> ds_last_flush (fst (deflate_gzip_header s)) = ds_last_flush s.
Proof.
  intros s. unfold deflate_gzip_header. cbv zeta.
  match goal with |- context [if negb (ds_pending ?X =? 0) then _ else _] => destruct (negb (ds_pending X =? 0)) end;
    cbn [fst snd]; intros H; [discriminate H|]. lf_push. reflexivity.
Qed.

Lemma f3_lf : forall s, snd (RefDeflateHdr5.f3_spec s) = None ->
  ds_last_flush (fst (RefDeflateHdr5.f3_spec s)) = ds_last_flush s.
Proof.
  intros s. unfold RefDeflateHdr5.f3_spec. cbv zeta.
  assert (L0 : ds_last_flush (if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s)
               = ds_last_flush s) by (lf_push; reflexivity).
  revert L0. generalize (if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s).
  intros s1 L0.
  destruct (ds_status s1 =? INIT_STATE).
  - pose proof (lf_zlib s1) as Z1. destruct (deflate_zlib_header s1) as [s2 [rc|]]; cbn [fst snd] in Z1 |- *.
    + intros H; discriminate H.
    + rewrite <- L0, <- (Z1 eq_refl).
      destruct (ds_status s2 =? GZIP_STATE); [|intros _; reflexivity].
      pose proof (lf_gzip s2) as G. destruct (deflate_gzip_header s2) as [s3 [rc|]]; cbn [fst snd] in G |- *;
        intros H; [discriminate H | exact (G eq_refl)].
  - rewrite <- L0. destruct (ds_status s1 =? GZIP_STATE); [|intros _; reflexivity].
    pose proof (lf_gzip s1) as G. destruct (deflate_gzip_header s1) as [s3 [rc|]]; cbn [fst snd] in G |- *;
      intros H; [discriminate H | exact (G eq_refl)].
Qed.

 
Lemma f3_lf_eq : forall s s', RefDeflateHdr5.f3_spec s = (s', None) -> ds_last_flush s' = ds_last_flush s.
Proof. intros s s' E. pose proof (f3_lf s) as H. rewrite E in H. exact (H eq_refl). Qed.
