(*              (the RDI text's deflate() row, LF2',           ): a deflate() result with last_flush = -2 is the
   input up to its stream: only f1's early returns leave last_flush alone. f2 sets it to the call's flush (>= 0), and
   every later write is -1 (the header states, the blocks and the tail return through `s->last_flush = -1`); the
   compress functions keep it (ZdLfKeepU,        's lvk frame with last_flush). So LF2', a fact of the fields
   [lff] guarded by last_flush = -2, carries across deflate() from the input. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz DeflateInvKeep DeflateInv
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdLfKeepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU.
Import ListNotations.
Local Open Scope Z_scope.

(** the fields LF2' reads, the status, and last_flush *)
Definition lff (s : deflate_state) :=
  (ds_strstart s, ds_block_start s, ds_lookahead s, ds_match_available s, ds_match_length s, ds_prev_length s,
   ds_last_flush s, ds_status s).

(** [LFk s t]: t keeps s's last_flush, or set it to -1 *)
Definition LFk (s t : deflate_state) : Prop := ds_last_flush t = ds_last_flush s \/ ds_last_flush t = -1.

Lemma LFk_trans : forall s t u, LFk s t -> LFk t u -> LFk s u.
Proof. unfold LFk. intros s t u [A|A] [B|B]; [left; congruence | right; exact B | right; congruence | right; exact B]. Qed.

Lemma lf_of : forall s t, lfk t = lfk s -> ds_last_flush t = ds_last_flush s.
Proof. intros s t H. unfold lfk in H. injection H as _ _ _ _ _ _ _ _ E. exact E. Qed.

Lemma lf_flush_pending : forall s, ds_last_flush (flush_pending s) = ds_last_flush s.
Proof. intros s. exact (lf_of _ _ (lfk_flush_pending s)). Qed.
Lemma lf_tr_align : forall s, ds_last_flush (tr_align s) = ds_last_flush s.
Proof. intros s. exact (lf_of _ _ (lfk_tr_align s)). Qed.
Lemma lf_tr_stored_block : forall s buf len last, ds_last_flush (tr_stored_block s buf len last) = ds_last_flush s.
Proof. intros. exact (lf_of _ _ (lfk_tr_stored_block s buf len last)). Qed.
Lemma lf_clear_hash : forall s, ds_last_flush (clear_hash s) = ds_last_flush s.
Proof. intros s. exact (lf_of _ _ (lfk_clear_hash s)). Qed.
Lemma lf_hcrc_update : forall gzh s beg, ds_last_flush (hcrc_update gzh s beg) = ds_last_flush s.
Proof. intros gzh s beg. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.
Lemma lf_puts : forall cs s, ds_last_flush (puts s cs) = ds_last_flush s.
Proof. induction cs as [|c r IH]; intros s; [reflexivity|]. cbn [puts]. rewrite IH. reflexivity. Qed.

(** case splits on the STATE-valued ifs and option matches only (a value-valued if, e.g. a header byte, does not
    touch last_flush), then last_flush through the steps by syntactic matches: a failed [rewrite] of an open pattern
    unfolds its way through every subterm (the first cut timed out at 240 s) *)
Local Ltac lfcase := repeat (cbv beta iota; match goal with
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
(** from the innermost step out: generalize each step with its last_flush equation (by its lemma, or by
    conversion when its argument is already a variable), so no check ever unfolds a nested step; then lia. A
    [change] / [rewrite] over the nested terms instead checks conversion through the trailer's 8-byte [puts] chain,
    whose unfolding is exponential (PrLh_lf_tail: the first step did not finish in 120 s) *)
Local Ltac lfgen T E := let H := fresh "L" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac lfg1 := match goal with
  | |- context [flush_pending ?x] => is_var x; lfgen (flush_pending x) (lf_flush_pending x)
  | |- context [puts ?x ?l] => is_var x; lfgen (puts x l) (lf_puts l x)
  | |- context [hcrc_update ?g ?x ?b] => is_var x; lfgen (hcrc_update g x b) (lf_hcrc_update g x b)
  | |- context [tr_align ?x] => is_var x; lfgen (tr_align x) (lf_tr_align x)
  | |- context [tr_stored_block ?x ?a ?b ?c] => is_var x; lfgen (tr_stored_block x a b c) (lf_tr_stored_block x a b c)
  | |- context [clear_hash ?x] => is_var x; lfgen (clear_hash x) (lf_clear_hash x)
  | |- context [set_last_flush ?x ?v] => is_var x;
      lfgen (set_last_flush x v) (eq_refl : ds_last_flush (set_last_flush x v) = v)
  | |- context [copy_extra ?g ?x ?n] => is_var x;
      lfgen (copy_extra g x n) (eq_refl : ds_last_flush (copy_extra g x n) = ds_last_flush x)
  | |- context [?F ?x ?v] => is_var x;
      lazymatch F with
      | set_status => idtac | set_strm => idtac | set_gzindex => idtac | set_pending => idtac
      | set_pending_buf => idtac | set_wrap => idtac | set_strstart => idtac | set_block_start => idtac
      | set_insert => idtac | put_byte => idtac | putShortMSB => idtac | crc_pending => idtac
      end;
      lfgen (F x v) (eq_refl : ds_last_flush (F x v) = ds_last_flush x)
  end.
Local Ltac lfgo := repeat lfg1; cbn [fst snd] in *; lia.

(** the front: f1's returns keep the fields; f2 leaves flush or -1 *)
Lemma f1_lff : forall s f a c, f1_spec s f = Some (a, c) -> lff a = lff s.
Proof.
  intros s f a c F1. revert F1. unfold f1_spec, err_return.
  repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
    lazymatch b with true => fail | false => fail | _ => destruct b end end);
    intros F1; try discriminate F1; injection F1 as <- <-; reflexivity.
Qed.

Lemma lf_f2 : forall s f, ds_last_flush (ZdHdrpApiU.f2_st' (f2_spec s f)) = f \/
                          ds_last_flush (ZdHdrpApiU.f2_st' (f2_spec s f)) = -1.
Proof. intros s f. unfold f2_spec, err_return. cbv zeta. lfcase; cbn [ZdHdrpApiU.f2_st']; lfgo. Qed.

(** the header states *)
Lemma lf_zlib : forall s, LFk s (fst (deflate_zlib_header s)).
Proof. intros s. unfold deflate_zlib_header. cbv zeta. unfold LFk. lfcase; lfgo. Qed.

Lemma lf_gzg : forall gzh s, LFk s (fst (deflate_gzip_header_g gzh s)).
Proof. intros gzh s. unfold deflate_gzip_header_g, deflate_gzip_header. cbv zeta. unfold LFk. lfcase; lfgo. Qed.

Lemma lf_xtrip : forall gzh s beg c, ds_last_flush (DeflateDeqGz.xtrip gzh s beg c) = ds_last_flush s.
Proof. intros. unfold DeflateDeqGz.xtrip. cbv zeta. lfgo. Qed.

Lemma lf_extra_loop : forall f gzh s beg lft, LFk s (ZdHdrpApiU.hel_st (extra_loop f gzh s beg lft)).
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [left; reflexivity |]. rewrite DeflateDeqGz.extra_loop_S.
  destruct (_ <? _); [| left; reflexivity].
  pose proof (lf_xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) as X.
  destruct (negb _); cbn [ZdHdrpApiU.hel_st].
  - right; reflexivity.
  - apply (LFk_trans _ (DeflateDeqGz.xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))));
      [left; exact X | apply IH].
Qed.

Lemma lf_str_pre : forall gzh s beg, LFk s (fst (fst (DeflateDeqGz.str_pre gzh s beg))).
Proof. intros. unfold DeflateDeqGz.str_pre, LFk. lfcase; lfgo. Qed.

Lemma lf_str_loop : forall f gzh str s beg, LFk s (ZdHdrpApiU.hsl_st (str_loop f gzh str s beg)).
Proof.
  induction f as [|f IH]; intros gzh str s beg; [left; reflexivity |]. rewrite DeflateDeqGz.str_loop_S.
  pose proof (lf_str_pre gzh s beg) as P.
  destruct (DeflateDeqGz.str_pre gzh s beg) as [[a b] c]. cbn [fst] in P. cbv beta iota.
  destruct c; [exact P |].
  destruct (_ =? 0); cbn [ZdHdrpApiU.hsl_st].
  - apply (LFk_trans _ a); [exact P | left; reflexivity].
  - apply (LFk_trans _ a); [exact P |].
    apply (LFk_trans _ (put_byte (set_gzindex a (ds_gzindex a + 1)) (buf_get str (ds_gzindex a))));
      [left; reflexivity | apply IH].
Qed.

Lemma lf_extra : forall gzh s, LFk s (fst (deflate_extra_state gzh s)).
Proof.
  intros gzh s. unfold deflate_extra_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_extra gzh); [| left; reflexivity]. cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (lf_extra_loop f gzh s b l) as L; destruct (extra_loop f gzh s b l) as [[[t b1] l1] | t] end;
    cbn [fst ZdHdrpApiU.hel_st] in L |- *.
  - apply (LFk_trans _ t); [exact L | left]. lfgo.
  - exact L.
Qed.

Lemma lf_name : forall gzh s, LFk s (fst (deflate_name_state gzh s)).
Proof.
  intros gzh s. unfold deflate_name_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_name gzh); [| left; reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (lf_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *.
  - apply (LFk_trans _ t); [exact L | left]. lfgo.
  - exact L.
Qed.

Lemma lf_comment : forall gzh s, LFk s (fst (deflate_comment_state gzh s)).
Proof.
  intros gzh s. unfold deflate_comment_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_comment gzh); [| left; reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (lf_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *.
  - apply (LFk_trans _ t); [exact L | left]. lfgo.
  - exact L.
Qed.

Lemma lf_hcrc : forall gzh s, LFk s (fst (deflate_hcrc_state gzh s)).
Proof.
  intros gzh s. destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|E].
  2: { rewrite (DeflateDeqGz.hcrc_state_other gzh s E). left; reflexivity. }
  rewrite (DeflateDeqGz.hcrc_state_eq gzh s E).
  unfold DeflateDeqGz.hcrc_ph1, DeflateDeqGz.hcrc_ph2, DeflateDeqGz.hcrc_room, DeflateDeqGz.hcrc_put, need_room, LFk.
  lfcase; lfgo.
Qed.

Lemma lf_fx : forall gzh s, LFk s (fst (from_extra gzh s)).
Proof.
  intros gzh s. unfold from_extra, from_name, from_comment.
  pose proof (lf_extra gzh s) as A. destruct (deflate_extra_state gzh s) as [a [rc|]]; cbn [fst] in A |- *; [exact A |].
  apply (LFk_trans _ a); [exact A |].
  pose proof (lf_name gzh a) as B. destruct (deflate_name_state gzh a) as [b [rc|]]; cbn [fst] in B |- *; [exact B |].
  apply (LFk_trans _ b); [exact B |].
  pose proof (lf_comment gzh b) as C. destruct (deflate_comment_state gzh b) as [c [rc|]]; cbn [fst] in C |- *;
    [exact C |].
  apply (LFk_trans _ c); [exact C | apply lf_hcrc].
Qed.

Lemma lf_f3g : forall gzh s, LFk s (fst (f3g_spec gzh s)).
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    assert (W0 : ds_last_flush (if b then set_status s BUSY_STATE else s) = ds_last_flush s) by (destruct b; reflexivity);
    set (s0 := if b then set_status s BUSY_STATE else s) in *
  end.
  clearbody s0. apply (LFk_trans _ s0); [left; exact W0 |].
  destruct (ds_status s0 =? INIT_STATE); cbv beta iota.
  - pose proof (lf_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *; [exact A |].
    apply (LFk_trans _ a); [exact A |].
    destruct (ds_status a =? GZIP_STATE); cbv beta iota.
    + pose proof (lf_gzg gzh a) as B. destruct (deflate_gzip_header_g gzh a) as [b [rc|]]; cbn [fst] in B |- *;
        [exact B |].
      apply (LFk_trans _ b); [exact B | apply lf_fx].
    + apply lf_fx.
  - destruct (ds_status s0 =? GZIP_STATE); cbv beta iota.
    + pose proof (lf_gzg gzh s0) as B. destruct (deflate_gzip_header_g gzh s0) as [b [rc|]]; cbn [fst] in B |- *;
        [exact B |].
      apply (LFk_trans _ b); [exact B | apply lf_fx].
    + apply lf_fx.
Qed.

(** the blocks and the tail *)
Lemma lf_blocks : forall t f, LFk t (fst (blocks_body t f)).
Proof.
  intros t f. unfold blocks_body.
  pose proof (lf_of _ _ (lfk_run_compress_func t f)) as HA.
  destruct (run_compress_func t f) as [a bs]. cbn [fst] in HA. cbv beta iota zeta.
  apply (LFk_trans _ a); [left; exact HA |]. unfold LFk.
  lfcase; lfgo.
Qed.

Lemma lf_tail : forall t f, ds_last_flush (fst (core_tail t f)) = ds_last_flush t.
Proof.
  intros t f. unfold core_tail.
  destruct (negb (f =? Z_FINISH)); [reflexivity |]. destruct (ds_wrap t <=? 0); [reflexivity |].
  rewrite trailer_puts. cbv zeta. lfcase; lfgo.
Qed.

(** a deflate_core_g result with last_flush = -2 came out of f1: its fields are the input's *)
Theorem lf_deflate_core_g : forall gzh s f, 0 <= f ->
  ds_last_flush (fst (deflate_core_g gzh s f)) = -2 -> lff (fst (deflate_core_g gzh s f)) = lff s.
Proof.
  intros gzh s f F0 LF. rewrite deflate_core_g_front in LF |- *. unfold front_spec_g in LF |- *.
  destruct (f1_spec s f) as [[a c]|] eqn:F1; cbv beta iota in LF |- *.
  - cbn [fst]. exact (f1_lff s f a c F1).
  - exfalso. pose proof (lf_f2 s f) as L2.
    destruct (f2_spec s f) as [a c | a | a]; cbn [ZdHdrpApiU.f2_st'] in L2; cbv beta iota in LF.
    + cbn [fst] in LF. lia.
    + pose proof (lf_f3g gzh a) as L3. destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in L3; cbv beta iota in LF.
      * cbn [fst] in LF. unfold LFk in L3. lia.
      * unfold blocks_or_idle in LF. unfold LFk in L3.
        destruct (blocks_cond b f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta iota in LF.
        -- pose proof (lf_blocks b f) as LB. destruct (blocks_body b f) as [c1 [rc|]]; cbn [fst] in LB, LF;
             unfold LFk in LB; [lia |]. rewrite lf_tail in LF. lia.
        -- cbn [fst] in LF. lia.
        -- rewrite lf_tail in LF. lia.
    + unfold blocks_or_idle in LF.
      destruct (blocks_cond a f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta iota in LF.
      * pose proof (lf_blocks a f) as LB. destruct (blocks_body a f) as [c1 [rc|]]; cbn [fst] in LB, LF;
          unfold LFk in LB; [lia |]. rewrite lf_tail in LF. lia.
      * cbn [fst] in LF. lia.
      * rewrite lf_tail in LF. lia.
Qed.

Corollary lf_deflate_gm : forall gzh ds zc f, 0 <= f ->
  ds_last_flush (fst (deflate_gm gzh ds zc f)) = -2 -> lff (fst (deflate_gm gzh ds zc f)) = lff ds.
Proof.
  intros gzh ds zc f F0 LF. rewrite ZdDeflResGU.gm_fstG in LF |- *.
  rewrite (lf_deflate_core_g gzh _ f F0 LF). destruct ds; reflexivity.
Qed.
