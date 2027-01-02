(*              (C',           ): deflate()'s front (f1's checks, f2's pending flush, the zlib / gzip / record header
   states) and its tail (the trailer) keep strstart, block_start, lookahead, avail_in and the level ([pf5]): they write
   pending bytes, the status, gzindex, the adler / msg of the stream, and flush pending output. Pushed through each
   step by generalizing from the inside out, as ZdRdiIbvU does for the status. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdCpPrimU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU ZdLvKeepU.
Import ListNotations.
Local Open Scope Z_scope.

Definition pf5 (s : deflate_state) : Z * Z * Z * Z * Z :=
  (ds_strstart s, ds_block_start s, ds_lookahead s, cs_avail_in (ds_strm s), ds_level s).

Lemma pf5_PFE : forall x y, pf5 y = pf5 x -> PFE x y /\ ds_level y = ds_level x.
Proof. unfold pf5, PFE, ain. intros x y E. injection E as E1 E2 E3 E4 E5. repeat split; assumption. Qed.

Lemma p5_fp : forall x, pf5 (flush_pending x) = pf5 x.
Proof.
  intros x. destruct (PFE_flush_pending x) as (A1 & A2 & A3 & A4).
  pose proof (ZdLvKeepU.lvk_flush_pending x) as L. unfold ZdLvKeepU.lvk in L. injection L as _ _ _ _ _ _ _ _ L.
  unfold pf5. unfold ain in A4. rewrite A1, A2, A3, A4, L. reflexivity.
Qed.

Lemma p5_puts : forall l x, pf5 (puts x l) = pf5 x.
Proof. induction l as [|c r IH]; intros x; [reflexivity |]. cbn [puts]. rewrite IH. reflexivity. Qed.

Lemma p5_hcrc : forall g x b, pf5 (hcrc_update g x b) = pf5 x.
Proof. intros g x b. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).

(** innermost first: each step on a variable is generalized with its pf5 equation (by its lemma, or by conversion) *)
Local Ltac p5gen T E := let H := fresh "P" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac p5g1 := match goal with
  | |- context [flush_pending ?x] => is_var x; p5gen (flush_pending x) (p5_fp x)
  | |- context [puts ?x ?l] => is_var x; p5gen (puts x l) (p5_puts l x)
  | |- context [hcrc_update ?g ?x ?b] => is_var x; p5gen (hcrc_update g x b) (p5_hcrc g x b)
  | |- context [DeflateDeqGz.hcrc_put ?x] => is_var x;
      p5gen (DeflateDeqGz.hcrc_put x) (eq_refl : pf5 (DeflateDeqGz.hcrc_put x) = pf5 x)
  | |- context [copy_extra ?g ?x ?n] => is_var x;
      p5gen (copy_extra g x n) (eq_refl : pf5 (copy_extra g x n) = pf5 x)
  | |- context [set_strm ?x (cset_adler (ds_strm ?x) ?v)] => is_var x;
      p5gen (set_strm x (cset_adler (ds_strm x) v)) (eq_refl : pf5 (set_strm x (cset_adler (ds_strm x) v)) = pf5 x)
  | |- context [set_strm ?x (cset_msg (ds_strm ?x) ?v)] => is_var x;
      p5gen (set_strm x (cset_msg (ds_strm x) v)) (eq_refl : pf5 (set_strm x (cset_msg (ds_strm x) v)) = pf5 x)
  | |- context [?F ?x ?v] => is_var x;
      lazymatch F with
      | set_status => idtac | set_gzindex => idtac | set_pending => idtac | set_pending_buf => idtac
      | set_wrap => idtac | set_last_flush => idtac | put_byte => idtac | putShortMSB => idtac | crc_pending => idtac
      | set_gzhead => idtac
      end;
      p5gen (F x v) (eq_refl : pf5 (F x v) = pf5 x)
  end.
Local Ltac p5go := repeat p5g1; cbn [fst snd] in *; congruence.
Local Ltac p5case := repeat (cbv beta iota; match goal with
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

Lemma p5_zlib : forall s, pf5 (fst (deflate_zlib_header s)) = pf5 s.
Proof. Time (intros s; unfold deflate_zlib_header; cbv zeta; p5case; p5go). Time Qed.

Lemma p5_gz : forall s, pf5 (fst (deflate_gzip_header s)) = pf5 s.
Proof. Time (intros s; unfold deflate_gzip_header; cbv zeta; p5case; p5go). Time Qed.

Lemma p5_gzg : forall gzh s, pf5 (fst (deflate_gzip_header_g gzh s)) = pf5 s.
Proof. Time (intros gzh s; unfold deflate_gzip_header_g, deflate_gzip_header; cbv zeta; p5case; p5go). Time Qed.

Lemma p5_xtrip : forall gzh s beg c, pf5 (DeflateDeqGz.xtrip gzh s beg c) = pf5 s.
Proof. intros. unfold DeflateDeqGz.xtrip. cbv zeta. p5go. Qed.

Lemma p5_extra_loop : forall f gzh s beg lft, pf5 (ZdHdrpApiU.hel_st (extra_loop f gzh s beg lft)) = pf5 s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [reflexivity |]. rewrite DeflateDeqGz.extra_loop_S.
  destruct (_ <? _); [| reflexivity].
  pose proof (p5_xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) as X.
  (* (C) the setter-chain cure (                 ; the statement is untouched): in the first case the goal is the
     frame of [set_last_flush (DeflateDeqGz.xtrip ..) (-1)]; `exact X` alone made the kernel (and the tactic) convert
     that setter over the whole xtrip state with X's frame of the state itself. The setter's frame equation is stated
     on VARIABLES (by conversion there) and rewritten in, so nothing is converted over the state *)
  assert (PL : forall x v, pf5 (set_last_flush x v) = pf5 x) by reflexivity.
  destruct (negb _); cbn [ZdHdrpApiU.hel_st]; [rewrite PL; exact X | rewrite IH; exact X].
Qed.

Lemma p5_str_pre : forall gzh s beg, pf5 (fst (fst (DeflateDeqGz.str_pre gzh s beg))) = pf5 s.
Proof. intros. unfold DeflateDeqGz.str_pre. p5case; p5go. Qed.

Lemma p5_str_loop : forall f gzh str s beg, pf5 (ZdHdrpApiU.hsl_st (str_loop f gzh str s beg)) = pf5 s.
Proof.
  induction f as [|f IH]; intros gzh str s beg; [reflexivity |]. rewrite DeflateDeqGz.str_loop_S.
  pose proof (p5_str_pre gzh s beg) as P.
  destruct (DeflateDeqGz.str_pre gzh s beg) as [[a b] c]. cbn [fst] in P. cbv beta iota.
  destruct c; [exact P |].
  destruct (_ =? 0); cbn [ZdHdrpApiU.hsl_st]; [exact P | rewrite IH; exact P].
Qed.

Lemma p5_extra : forall gzh s, pf5 (fst (deflate_extra_state gzh s)) = pf5 s.
Proof.
  intros gzh s. unfold deflate_extra_state. destruct (negb _); [reflexivity |].
  destruct (gzh_extra gzh); [| cbv zeta; p5case; p5go]. cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (p5_extra_loop f gzh s b l) as L; destruct (extra_loop f gzh s b l) as [[[t b1] l1] | t] end;
    cbn [fst ZdHdrpApiU.hel_st] in L |- *; [p5case; p5go | exact L].
Qed.

Lemma p5_name : forall gzh s, pf5 (fst (deflate_name_state gzh s)) = pf5 s.
Proof.
  intros gzh s. unfold deflate_name_state. destruct (negb _); [reflexivity |].
  destruct (gzh_name gzh); [| cbv zeta; p5case; p5go]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (p5_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *; [p5case; p5go | exact L].
Qed.

Lemma p5_comment : forall gzh s, pf5 (fst (deflate_comment_state gzh s)) = pf5 s.
Proof.
  intros gzh s. unfold deflate_comment_state. destruct (negb _); [reflexivity |].
  destruct (gzh_comment gzh); [| cbv zeta; p5case; p5go]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (p5_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *; [p5case; p5go | exact L].
Qed.

Lemma p5_hcrc_state : forall gzh s, pf5 (fst (deflate_hcrc_state gzh s)) = pf5 s.
Proof.
  intros gzh s. destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|E].
  2: { rewrite (DeflateDeqGz.hcrc_state_other gzh s E). reflexivity. }
  rewrite (DeflateDeqGz.hcrc_state_eq gzh s E).
  unfold DeflateDeqGz.hcrc_ph1, DeflateDeqGz.hcrc_ph2, DeflateDeqGz.hcrc_room, need_room.
  p5case; p5go.
Qed.

Lemma p5_fx : forall gzh s, pf5 (fst (from_extra gzh s)) = pf5 s.
Proof.
  intros gzh s. unfold from_extra, from_name, from_comment.
  pose proof (p5_extra gzh s) as A. destruct (deflate_extra_state gzh s) as [a [rc|]]; cbn [fst] in A |- *; [exact A |].
  pose proof (p5_name gzh a) as B. destruct (deflate_name_state gzh a) as [b [rc|]]; cbn [fst] in B |- *; [congruence |].
  pose proof (p5_comment gzh b) as C. destruct (deflate_comment_state gzh b) as [c [rc|]]; cbn [fst] in C |- *;
    [congruence |].
  pose proof (p5_hcrc_state gzh c) as D. congruence.
Qed.

Lemma p5_f3g : forall gzh s, pf5 (fst (f3g_spec gzh s)) = pf5 s.
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    assert (E0 : pf5 (if b then set_status s BUSY_STATE else s) = pf5 s) by (destruct b; reflexivity);
    revert E0; generalize (if b then set_status s BUSY_STATE else s); intros s0 E0
  end.
  destruct (ds_status s0 =? INIT_STATE); cbv beta iota.
  - pose proof (p5_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *; [congruence |].
    destruct (ds_status a =? GZIP_STATE); cbv beta iota.
    + pose proof (p5_gzg gzh a) as B. destruct (deflate_gzip_header_g gzh a) as [b [rc|]]; cbn [fst] in B |- *;
        [congruence |]. pose proof (p5_fx gzh b). congruence.
    + pose proof (p5_fx gzh a). congruence.
  - destruct (ds_status s0 =? GZIP_STATE); cbv beta iota.
    + pose proof (p5_gzg gzh s0) as B. destruct (deflate_gzip_header_g gzh s0) as [b [rc|]]; cbn [fst] in B |- *;
        [congruence |]. pose proof (p5_fx gzh b). congruence.
    + pose proof (p5_fx gzh s0). congruence.
Qed.

Lemma p5_f3 : forall s, pf5 (fst (f3_spec s)) = pf5 s.
Proof.
  intros s. unfold f3_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    assert (E0 : pf5 (if b then set_status s BUSY_STATE else s) = pf5 s) by (destruct b; reflexivity);
    revert E0; generalize (if b then set_status s BUSY_STATE else s); intros s0 E0
  end.
  destruct (ds_status s0 =? INIT_STATE); cbv beta iota.
  - pose proof (p5_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *; [congruence |].
    destruct (ds_status a =? GZIP_STATE); cbv beta iota.
    + pose proof (p5_gz a) as B. destruct (deflate_gzip_header a) as [b r]; cbn [fst] in B |- *. congruence.
    + cbn [fst]. congruence.
  - destruct (ds_status s0 =? GZIP_STATE); cbv beta iota.
    + pose proof (p5_gz s0) as B. destruct (deflate_gzip_header s0) as [b r]; cbn [fst] in B |- *. congruence.
    + cbn [fst]. congruence.
Qed.

Lemma p5_f1 : forall s f a c, f1_spec s f = Some (a, c) -> pf5 a = pf5 s.
Proof.
  intros s f a c F1. revert F1. unfold f1_spec, err_return.
  ifs; intros F1; try discriminate F1; injection F1 as <- <-; reflexivity.
Qed.

Lemma p5_f2 : forall s f, pf5 (ZdHdrpApiU.f2_st' (f2_spec s f)) = pf5 s.
Proof. intros s f. unfold f2_spec, err_return. cbv zeta. p5case; cbn [ZdHdrpApiU.f2_st']; p5go. Qed.

Lemma p5_trailer : forall s, pf5 (fst (deflate_trailer s)) = pf5 s.
Proof. Time (intros s; unfold deflate_trailer; cbv zeta; p5case; p5go). Time Qed.

Lemma p5_tail : forall t f, pf5 (fst (core_tail t f)) = pf5 t.
Proof.
  intros t f. unfold core_tail. destruct (negb _); [reflexivity |]. destruct (_ <=? 0); [reflexivity |].
  apply p5_trailer.
Qed.
