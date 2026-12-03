(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 3): the TWIN of                  for the new pair
   ZdHzNewU.HZ14: a copy of that text with the tuple [hproj] extended by ds_insert (the sharp bound reads it) and
   named [hproj14]; the proofs are the same sentences. ZdHzFrontU itself is not edited. NEW (one list row).
   The text copied: *)
(*         (S6.4 part 2, piece (b),           ): the front and the tail of a deflate() call keep what HZ reads and the
   input count. ZdDeqDeflateU's window-field frames (proofs as there) with [hproj14] for [wproj]: prev, head, w_size,
   hash_size, level, strstart, matches and cs_avail_in. The front's strm writes (adler, msg, the pending flush) keep
   the input count. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  RefDeflateEnd1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqSend DeflateDeqCore DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqEarlyU.
Import ListNotations.
Local Open Scope Z_scope.

(** what HZ14 reads, the position it reads (strstart, matches, insert), and the input count *)
Definition hproj14 (s : deflate_state) :=
  (ds_prev s, ds_head s, ds_w_size s, ds_hash_size s, ds_level s, ds_strstart s, ds_matches s, cs_avail_in (ds_strm s),
   ds_insert s, ds_lookahead s).

Lemma hp_strm_adler : forall s a, hproj14 (set_strm s (cset_adler (ds_strm s) a)) = hproj14 s. Proof. reflexivity. Qed.
Lemma hp_strm_msg : forall s m, hproj14 (set_strm s (cset_msg (ds_strm s) m)) = hproj14 s. Proof. reflexivity. Qed.

Lemma hp_put : forall s c, hproj14 (put_byte s c) = hproj14 s. Proof. intros [] c; reflexivity. Qed.
Lemma hp_status : forall s v, hproj14 (set_status s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_gzindex : forall s v, hproj14 (set_gzindex s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_last_flush : forall s v, hproj14 (set_last_flush s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_pending : forall s v, hproj14 (set_pending s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_pending_buf : forall s v, hproj14 (set_pending_buf s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_pending_out : forall s v, hproj14 (set_pending_out s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_bi_buf : forall s v, hproj14 (set_bi_buf s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_bi_valid : forall s v, hproj14 (set_bi_valid s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_wrap : forall s v, hproj14 (set_wrap s v) = hproj14 s. Proof. intros [] v; reflexivity. Qed.
Lemma hp_copy_extra : forall gzh s n, hproj14 (copy_extra gzh s n) = hproj14 s. Proof. intros gzh [] n; reflexivity. Qed.
Lemma hp_crc : forall s b, hproj14 (crc_pending s b) = hproj14 s. Proof. intros [] b; reflexivity. Qed.

Create HintDb hpdb.
#[local] Hint Rewrite hp_put hp_status hp_gzindex hp_last_flush hp_pending hp_pending_buf hp_strm_adler hp_strm_msg hp_pending_out
  hp_bi_buf hp_bi_valid hp_wrap hp_copy_extra hp_crc : hpdb.

Lemma hp_hcrc : forall gzh s b, hproj14 (hcrc_update gzh s b) = hproj14 s.
Proof. intros gzh s b. unfold hcrc_update. destruct (_ && _); [apply hp_crc | reflexivity]. Qed.
#[local] Hint Rewrite hp_hcrc : hpdb.

Lemma hp_psm : forall s b, hproj14 (putShortMSB s b) = hproj14 s.
Proof. intros s b. unfold putShortMSB. cbv zeta. autorewrite with hpdb. reflexivity. Qed.
#[local] Hint Rewrite hp_psm : hpdb.

Lemma hp_bi_flush : forall s, hproj14 (bi_flush s) = hproj14 s.
Proof.
  intros s. unfold bi_flush, put_short. destruct (_ =? 16); [|destruct (8 <=? _)]; cbv zeta; autorewrite with hpdb;
    reflexivity.
Qed.
#[local] Hint Rewrite hp_bi_flush : hpdb.

(** split every boolean test in the goal (each branch keeps the window fields) *)
Local Ltac ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] => lazymatch b with true => fail | false => fail | _ => destruct b end
  end.

Lemma hp_flush : forall s, hproj14 (flush_pending s) = hproj14 s.
Proof. intros s. unfold flush_pending, tr_flush_bits. cbv zeta. rewrite <- (hp_bi_flush s). ifs; reflexivity. Qed.
#[local] Hint Rewrite hp_flush : hpdb.

Lemma hp_puts : forall cs s, hproj14 (puts s cs) = hproj14 s.
Proof. induction cs as [|c r IH]; intros s; [reflexivity|]. cbn [puts]. rewrite IH. apply hp_put. Qed.
#[local] Hint Rewrite hp_puts : hpdb.

(*     (        ): hzf_zlib / hzf_gzipg without `ifs` (it split every test, byte values included: 32 / 96 branches).
   PROJ is peeled setter by setter (syntactic match, fully instantiated rewrite), pushed through the state-level
   tests, and the tests are merged once every branch is `PROJ s` *)
Lemma hp_if_r30f14 : forall (b : bool) (x y : deflate_state), hproj14 (if b then x else y) = if b then hproj14 x else hproj14 y.
Proof. intros [] x y; reflexivity. Qed.
Lemma fst_if_r30f14 : forall {A B : Type} (b : bool) (p q : A * B), fst (if b then p else q) = if b then fst p else fst q.
Proof. intros A B [] p q; reflexivity. Qed.
Lemma if_eq_r30f14 : forall {A : Type} (b : bool) (x y z : A), x = z -> y = z -> (if b then x else y) = z.
Proof. intros A [] x y z X Y; assumption. Qed.
Local Ltac hp_peel_r30f14 :=
  repeat match goal with
  | |- context [hproj14 (if ?b then ?x else ?y)] => rewrite (hp_if_r30f14 b x y)
  | |- context [hproj14 (set_strm ?x (cset_adler (ds_strm ?x) ?a))] => rewrite (hp_strm_adler x a)
  | |- context [hproj14 (set_strm ?x (cset_msg (ds_strm ?x) ?a))] => rewrite (hp_strm_msg x a)
  | |- context [hproj14 (put_byte ?x ?a)] => rewrite (hp_put x a)
  | |- context [hproj14 (set_status ?x ?a)] => rewrite (hp_status x a)
  | |- context [hproj14 (set_gzindex ?x ?a)] => rewrite (hp_gzindex x a)
  | |- context [hproj14 (set_last_flush ?x ?a)] => rewrite (hp_last_flush x a)
  | |- context [hproj14 (set_pending ?x ?a)] => rewrite (hp_pending x a)
  | |- context [hproj14 (set_pending_buf ?x ?a)] => rewrite (hp_pending_buf x a)
  | |- context [hproj14 (set_pending_out ?x ?a)] => rewrite (hp_pending_out x a)
  | |- context [hproj14 (set_bi_buf ?x ?a)] => rewrite (hp_bi_buf x a)
  | |- context [hproj14 (set_bi_valid ?x ?a)] => rewrite (hp_bi_valid x a)
  | |- context [hproj14 (set_wrap ?x ?a)] => rewrite (hp_wrap x a)
  | |- context [hproj14 (copy_extra ?g ?x ?a)] => rewrite (hp_copy_extra g x a)
  | |- context [hproj14 (crc_pending ?x ?a)] => rewrite (hp_crc x a)
  | |- context [hproj14 (hcrc_update ?g ?x ?a)] => rewrite (hp_hcrc g x a)
  | |- context [hproj14 (putShortMSB ?x ?a)] => rewrite (hp_psm x a)
  | |- context [hproj14 (bi_flush ?x)] => rewrite (hp_bi_flush x)
  | |- context [hproj14 (flush_pending ?x)] => rewrite (hp_flush x)
  | |- context [hproj14 (puts ?x ?a)] => rewrite (hp_puts a x)
  end.
Local Ltac hp_fin_r30f14 :=
  cbv beta iota;
  repeat match goal with |- context [fst (if ?b then ?p else ?q)] => rewrite (@fst_if_r30f14 _ _ b p q) end;
  cbn [fst]; hp_peel_r30f14; repeat apply if_eq_r30f14; reflexivity.

(** a step's result keeps the window fields *)
Definition hkeep {A} (s : deflate_state) (r : deflate_state * A) : Prop := hproj14 (fst r) = hproj14 s.

Local Ltac hp_fin := cbv beta iota; cbn [fst]; autorewrite with hpdb; reflexivity.

Lemma hzf_zlib : forall s, hkeep s (deflate_zlib_header s).
Proof. intros s. unfold hkeep. rewrite deflate_zlib_header_spec. unfold zlib_s3_spec. cbv zeta. hp_fin_r30f14. Qed.

Lemma hzf_gzip0 : forall s, hkeep s (deflate_gzip_header s).
Proof. intros s. unfold hkeep, deflate_gzip_header. cbv zeta. ifs; hp_fin. Qed.

Lemma hzf_gzipg : forall gzh s, hkeep s (deflate_gzip_header_g gzh s).
Proof.
  intros gzh s. unfold deflate_gzip_header_g. destruct (ds_gzhead s =? 0); [apply hzf_gzip0|].
  unfold hkeep. cbv zeta. destruct (gzh_extra gzh); hp_fin_r30f14.
Qed.

(** the state a loop ends with, either way *)
Definition hz_el_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (t, _, _) => t | inr t => t end.
Definition hz_sl_st (r : (deflate_state * Z) + deflate_state) : deflate_state :=
  match r with inl (t, _) => t | inr t => t end.

Lemma hzf_extra_loop : forall f gzh s beg lft, hproj14 (hz_el_st (extra_loop f gzh s beg lft)) = hproj14 s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [reflexivity|].
  rewrite extra_loop_S. cbv zeta. ifs; cbv beta iota; cbn [hz_el_st]; rewrite ?IH; unfold ex_fill; cbv zeta;
    autorewrite with hpdb; reflexivity.
Qed.

Lemma hzf_str_loop : forall f gzh str s beg, hproj14 (hz_sl_st (str_loop f gzh str s beg)) = hproj14 s.
Proof.
  induction f as [|f IH]; intros gzh str s beg; [reflexivity|].
  rewrite str_loop_S. unfold str_room. cbv zeta. ifs; cbv beta iota; cbn [hz_sl_st]; rewrite ?IH;
    autorewrite with hpdb; reflexivity.
Qed.

Lemma hzf_extra : forall gzh s, hkeep s (deflate_extra_state gzh s).
Proof.
  intros gzh s. unfold hkeep, deflate_extra_state. destruct (negb (ds_status s =? EXTRA_STATE)); [reflexivity|].
  destruct (gzh_extra gzh); [| cbv beta iota; cbn [fst]; autorewrite with hpdb; reflexivity].
  cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (hzf_extra_loop f gzh s b l) as W; destruct (extra_loop f gzh s b l) as [[[t bb] ll] | t] end;
    cbn [hz_el_st] in W; cbv beta iota; cbn [fst]; autorewrite with hpdb; exact W.
Qed.

Lemma hzf_name : forall gzh s, hkeep s (deflate_name_state gzh s).
Proof.
  intros gzh s. unfold hkeep, deflate_name_state. destruct (negb (ds_status s =? NAME_STATE)); [reflexivity|].
  destruct (gzh_name gzh); [| cbv beta iota; cbn [fst]; autorewrite with hpdb; reflexivity].
  cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (hzf_str_loop f gzh str s b) as W; destruct (str_loop f gzh str s b) as [[t bb] | t] end;
    cbn [hz_sl_st] in W; cbv beta iota; cbn [fst]; autorewrite with hpdb; exact W.
Qed.

Lemma hzf_comment : forall gzh s, hkeep s (deflate_comment_state gzh s).
Proof.
  intros gzh s. unfold hkeep, deflate_comment_state. destruct (negb (ds_status s =? COMMENT_STATE)); [reflexivity|].
  destruct (gzh_comment gzh); [| cbv beta iota; cbn [fst]; autorewrite with hpdb; reflexivity].
  cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (hzf_str_loop f gzh str s b) as W; destruct (str_loop f gzh str s b) as [[t bb] | t] end;
    cbn [hz_sl_st] in W; cbv beta iota; cbn [fst]; autorewrite with hpdb; exact W.
Qed.

Lemma hzf_hcrcst : forall gzh s, hkeep s (deflate_hcrc_state gzh s).
Proof. intros gzh s. unfold hkeep, deflate_hcrc_state, need_room. cbv zeta. ifs; hp_fin. Qed.

(** a chain step: the first step keeps the fields, and so does every continuation *)
Lemma hzf_bind : forall s (r : deflate_state * option Z) (K : deflate_state -> deflate_state * option Z),
  hkeep s r -> (forall t, hkeep t (K t)) ->
  hkeep s (match r with (t, Some rc) => (t, Some rc) | (t, None) => K t end).
Proof. intros s [t [rc|]] K W KW; unfold hkeep in *; cbn [fst] in *; [exact W | rewrite KW; exact W]. Qed.

Lemma hzf_from_extra : forall gzh s, hkeep s (from_extra gzh s).
Proof.
  intros gzh s. unfold from_extra. apply hzf_bind; [apply hzf_extra|].
  intros v. unfold from_name. apply hzf_bind; [apply hzf_name|].
  intros w. unfold from_comment. apply hzf_bind; [apply hzf_comment|].
  intros x. apply hzf_hcrcst.
Qed.

Lemma hzf_trans : forall {A} s s0 (r : deflate_state * A), hproj14 s0 = hproj14 s -> hkeep s0 r -> hkeep s r.
Proof. intros A s s0 r E W. unfold hkeep in *. rewrite W. exact E. Qed.

Lemma hzf_f3g : forall gzh s, hkeep s (f3g_spec gzh s).
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  set (s0 := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s).
  assert (W0 : hproj14 s0 = hproj14 s) by (unfold s0; ifs; autorewrite with hpdb; reflexivity).
  clearbody s0. apply (hzf_trans s s0 _ W0).
  apply hzf_bind; [destruct (ds_status s0 =? INIT_STATE); [apply hzf_zlib | reflexivity]|].
  intros t. apply hzf_bind; [destruct (ds_status t =? GZIP_STATE); [apply hzf_gzipg | reflexivity]|].
  intros u. apply hzf_from_extra.
Qed.

(** the state each phase hands on *)
Definition hz_f2_st (o : f2_out) : deflate_state := match o with F2Ret a _ => a | F2Hdr a => a | F2Fin a => a end.
Definition hz_fo_st (o : front_out) : deflate_state :=
  match o with FrontRet a _ => a | FrontBlocks a => a | FrontIdle a => a end.

Lemma hzf_f2 : forall s f, hproj14 (hz_f2_st (f2_spec s f)) = hproj14 s.
Proof. intros s f. unfold f2_spec, err_return. cbv zeta. ifs; cbv beta iota; cbn [hz_f2_st]; autorewrite with hpdb; reflexivity. Qed.

Lemma hz_fo_boi : forall s f, hz_fo_st (blocks_or_idle s f) = s.
Proof. intros s f. unfold blocks_or_idle. ifs; reflexivity. Qed.

Lemma hzf_front : forall gzh s f, hproj14 (hz_fo_st (front_spec_g gzh s f)) = hproj14 s.
Proof.
  intros gzh s f. unfold front_spec_g.
  destruct (f1_spec s f) as [[a c]|] eqn:F1.
  - cbn [hz_fo_st]. revert F1. unfold f1_spec, err_return. ifs; intros F1; first [discriminate | injection F1 as <- <-; autorewrite with hpdb;
      reflexivity].
  - pose proof (hzf_f2 s f) as W2. destruct (f2_spec s f) as [a c | a | a]; cbn [hz_f2_st] in W2.
    + exact W2.
    + pose proof (hzf_f3g gzh a) as W3. unfold hkeep in W3.
      destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in W3; cbn [hz_fo_st]; rewrite ?hz_fo_boi; congruence.
    + rewrite hz_fo_boi. exact W2.
Qed.

Lemma hzf_tail : forall s f, hkeep s (core_tail s f).
Proof.
  intros s f. unfold hkeep, core_tail. ifs; [reflexivity | reflexivity |].
  rewrite trailer_puts. cbv zeta. ifs; cbn [fst]; autorewrite with hpdb; reflexivity.
Qed.
