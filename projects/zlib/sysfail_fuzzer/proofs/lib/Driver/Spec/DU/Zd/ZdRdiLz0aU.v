(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateDeqGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require Import ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpApiU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdLvKeepU.
Import ListNotations.
Local Open Scope Z_scope.

Definition pf4 (s : deflate_state) : Z * Z * Z * Z :=
  (ds_match_available s, ds_match_length s, ds_prev_length s, ds_strategy s).

Lemma p4_fp : forall x, pf4 (flush_pending x) = pf4 x.
Proof.
  intros x. unfold flush_pending. cbv zeta.
  pose proof (kp_tr_flush_bits x) as K. remember (tr_flush_bits x) as t eqn:Et. clear Et.
  unfold pf4. rewrite <- (kp_match_available _ _ K), <- (kp_match_length _ _ K), <- (kp_prev_length _ _ K),
    <- (kp_strategy _ _ K).
  repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end); reflexivity.
Qed.

Lemma p4_puts : forall l x, pf4 (puts x l) = pf4 x.
Proof. induction l as [|c r IH]; intros x; [reflexivity |]. cbn [puts]. rewrite IH. reflexivity. Qed.

Lemma p4_hcrc : forall g x b, pf4 (hcrc_update g x b) = pf4 x.
Proof. intros g x b. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).

 
Local Ltac p4gen T E := let H := fresh "P" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac p4g1 := match goal with
  | |- context [flush_pending ?x] => is_var x; p4gen (flush_pending x) (p4_fp x)
  | |- context [puts ?x ?l] => is_var x; p4gen (puts x l) (p4_puts l x)
  | |- context [hcrc_update ?g ?x ?b] => is_var x; p4gen (hcrc_update g x b) (p4_hcrc g x b)
  | |- context [DeflateDeqGz.hcrc_put ?x] => is_var x;
      p4gen (DeflateDeqGz.hcrc_put x) (eq_refl : pf4 (DeflateDeqGz.hcrc_put x) = pf4 x)
  | |- context [copy_extra ?g ?x ?n] => is_var x;
      p4gen (copy_extra g x n) (eq_refl : pf4 (copy_extra g x n) = pf4 x)
  | |- context [set_strm ?x (cset_adler (ds_strm ?x) ?v)] => is_var x;
      p4gen (set_strm x (cset_adler (ds_strm x) v)) (eq_refl : pf4 (set_strm x (cset_adler (ds_strm x) v)) = pf4 x)
  | |- context [set_strm ?x (cset_msg (ds_strm ?x) ?v)] => is_var x;
      p4gen (set_strm x (cset_msg (ds_strm x) v)) (eq_refl : pf4 (set_strm x (cset_msg (ds_strm x) v)) = pf4 x)
  | |- context [?F ?x ?v] => is_var x;
      lazymatch F with
      | set_status => idtac | set_gzindex => idtac | set_pending => idtac | set_pending_buf => idtac
      | set_wrap => idtac | set_last_flush => idtac | put_byte => idtac | putShortMSB => idtac | crc_pending => idtac
      | set_gzhead => idtac
      end;
      p4gen (F x v) (eq_refl : pf4 (F x v) = pf4 x)
  end.
Local Ltac p4go := repeat p4g1; cbn [fst snd] in *; congruence.
Local Ltac p4case := repeat (cbv beta iota; match goal with
  | |- context [if ?b then ?x else _] =>
      lazymatch b with true => fail | false => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct b
        | (_ * _)%type => destruct b
        | f2_out => destruct b
        end end
  | |- context [match ?o with Some _ => ?x | None => _ end] =>
      lazymatch o with Some _ => fail | None => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct o
        | (_ * _)%type => destruct o
        | f2_out => destruct o
        end end
  end).

Lemma p4_zlib : forall s, pf4 (fst (deflate_zlib_header s)) = pf4 s.
Proof. Time (intros s; unfold deflate_zlib_header; cbv zeta; p4case; p4go). Time Qed.

Lemma p4_gz : forall s, pf4 (fst (deflate_gzip_header s)) = pf4 s.
Proof. Time (intros s; unfold deflate_gzip_header; cbv zeta; p4case; p4go). Time Qed.

Lemma p4_gzg : forall gzh s, pf4 (fst (deflate_gzip_header_g gzh s)) = pf4 s.
Proof. Time (intros gzh s; unfold deflate_gzip_header_g, deflate_gzip_header; cbv zeta; p4case; p4go). Time Qed.

Lemma p4_xtrip : forall gzh s beg c, pf4 (DeflateDeqGz.xtrip gzh s beg c) = pf4 s.
Proof. intros. unfold DeflateDeqGz.xtrip. cbv zeta. p4go. Qed.

Lemma p4_extra_loop : forall f gzh s beg lft, pf4 (ZdHdrpApiU.hel_st (extra_loop f gzh s beg lft)) = pf4 s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [reflexivity |]. rewrite DeflateDeqGz.extra_loop_S.
  destruct (_ <? _); [| reflexivity].
  pose proof (p4_xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) as X.
  

  assert (PL : forall x v, pf4 (set_last_flush x v) = pf4 x) by reflexivity.
  destruct (negb _); cbn [ZdHdrpApiU.hel_st]; [rewrite PL; exact X | rewrite IH; exact X].
Qed.

Lemma p4_str_pre : forall gzh s beg, pf4 (fst (fst (DeflateDeqGz.str_pre gzh s beg))) = pf4 s.
Proof. intros. unfold DeflateDeqGz.str_pre. p4case; p4go. Qed.

Lemma p4_str_loop : forall f gzh str s beg, pf4 (ZdHdrpApiU.hsl_st (str_loop f gzh str s beg)) = pf4 s.
Proof.
  induction f as [|f IH]; intros gzh str s beg; [reflexivity |]. rewrite DeflateDeqGz.str_loop_S.
  pose proof (p4_str_pre gzh s beg) as P.
  destruct (DeflateDeqGz.str_pre gzh s beg) as [[a b] c]. cbn [fst] in P. cbv beta iota.
  destruct c; [exact P |].
  destruct (_ =? 0); cbn [ZdHdrpApiU.hsl_st]; [exact P | rewrite IH; exact P].
Qed.

Lemma p4_extra : forall gzh s, pf4 (fst (deflate_extra_state gzh s)) = pf4 s.
Proof.
  intros gzh s. unfold deflate_extra_state. destruct (negb _); [reflexivity |].
  destruct (gzh_extra gzh); [| cbv zeta; p4case; p4go]. cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (p4_extra_loop f gzh s b l) as L; destruct (extra_loop f gzh s b l) as [[[t b1] l1] | t] end;
    cbn [fst ZdHdrpApiU.hel_st] in L |- *; [p4case; p4go | exact L].
Qed.

Lemma p4_name : forall gzh s, pf4 (fst (deflate_name_state gzh s)) = pf4 s.
Proof.
  intros gzh s. unfold deflate_name_state. destruct (negb _); [reflexivity |].
  destruct (gzh_name gzh); [| cbv zeta; p4case; p4go]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (p4_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *; [p4case; p4go | exact L].
Qed.

Lemma p4_comment : forall gzh s, pf4 (fst (deflate_comment_state gzh s)) = pf4 s.
Proof.
  intros gzh s. unfold deflate_comment_state. destruct (negb _); [reflexivity |].
  destruct (gzh_comment gzh); [| cbv zeta; p4case; p4go]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (p4_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *; [p4case; p4go | exact L].
Qed.

Lemma p4_hcrc_state : forall gzh s, pf4 (fst (deflate_hcrc_state gzh s)) = pf4 s.
Proof.
  intros gzh s. destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|E].
  2: { rewrite (DeflateDeqGz.hcrc_state_other gzh s E). reflexivity. }
  rewrite (DeflateDeqGz.hcrc_state_eq gzh s E).
  unfold DeflateDeqGz.hcrc_ph1, DeflateDeqGz.hcrc_ph2, DeflateDeqGz.hcrc_room, need_room.
  p4case; p4go.
Qed.

Lemma p4_fx : forall gzh s, pf4 (fst (from_extra gzh s)) = pf4 s.
Proof.
  intros gzh s. unfold from_extra, from_name, from_comment.
  pose proof (p4_extra gzh s) as A. destruct (deflate_extra_state gzh s) as [a [rc|]]; cbn [fst] in A |- *; [exact A |].
  pose proof (p4_name gzh a) as B. destruct (deflate_name_state gzh a) as [b [rc|]]; cbn [fst] in B |- *; [congruence |].
  pose proof (p4_comment gzh b) as C. destruct (deflate_comment_state gzh b) as [c [rc|]]; cbn [fst] in C |- *;
    [congruence |].
  pose proof (p4_hcrc_state gzh c) as D. congruence.
Qed.

Lemma p4_f3g : forall gzh s, pf4 (fst (f3g_spec gzh s)) = pf4 s.
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    assert (E0 : pf4 (if b then set_status s BUSY_STATE else s) = pf4 s) by (destruct b; reflexivity);
    revert E0; generalize (if b then set_status s BUSY_STATE else s); intros s0 E0
  end.
  destruct (ds_status s0 =? INIT_STATE); cbv beta iota.
  - pose proof (p4_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *; [congruence |].
    destruct (ds_status a =? GZIP_STATE); cbv beta iota.
    + pose proof (p4_gzg gzh a) as B. destruct (deflate_gzip_header_g gzh a) as [b [rc|]]; cbn [fst] in B |- *;
        [congruence |]. pose proof (p4_fx gzh b). congruence.
    + pose proof (p4_fx gzh a). congruence.
  - destruct (ds_status s0 =? GZIP_STATE); cbv beta iota.
    + pose proof (p4_gzg gzh s0) as B. destruct (deflate_gzip_header_g gzh s0) as [b [rc|]]; cbn [fst] in B |- *;
        [congruence |]. pose proof (p4_fx gzh b). congruence.
    + pose proof (p4_fx gzh s0). congruence.
Qed.

Lemma p4_f3 : forall s, pf4 (fst (f3_spec s)) = pf4 s.
Proof.
  intros s. unfold f3_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    assert (E0 : pf4 (if b then set_status s BUSY_STATE else s) = pf4 s) by (destruct b; reflexivity);
    revert E0; generalize (if b then set_status s BUSY_STATE else s); intros s0 E0
  end.
  destruct (ds_status s0 =? INIT_STATE); cbv beta iota.
  - pose proof (p4_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *; [congruence |].
    destruct (ds_status a =? GZIP_STATE); cbv beta iota.
    + pose proof (p4_gz a) as B. destruct (deflate_gzip_header a) as [b r]; cbn [fst] in B |- *. congruence.
    + cbn [fst]. congruence.
  - destruct (ds_status s0 =? GZIP_STATE); cbv beta iota.
    + pose proof (p4_gz s0) as B. destruct (deflate_gzip_header s0) as [b r]; cbn [fst] in B |- *. congruence.
    + cbn [fst]. congruence.
Qed.

Lemma p4_f1 : forall s f a c, f1_spec s f = Some (a, c) -> pf4 a = pf4 s.
Proof.
  intros s f a c F1. revert F1. unfold f1_spec, err_return.
  ifs; intros F1; try discriminate F1; injection F1 as <- <-; reflexivity.
Qed.

Lemma p4_f2 : forall s f, pf4 (ZdHdrpApiU.f2_st' (f2_spec s f)) = pf4 s.
Proof. intros s f. unfold f2_spec, err_return. cbv zeta. p4case; cbn [ZdHdrpApiU.f2_st']; p4go. Qed.

Lemma p4_trailer : forall s, pf4 (fst (deflate_trailer s)) = pf4 s.
Proof. Time (intros s; unfold deflate_trailer; cbv zeta; p4case; p4go). Time Qed.

Lemma p4_tail : forall t f, pf4 (fst (core_tail t f)) = pf4 t.
Proof.
  intros t f. unfold core_tail. destruct (negb _); [reflexivity |]. destruct (_ <=? 0); [reflexivity |].
  apply p4_trailer.
Qed.
