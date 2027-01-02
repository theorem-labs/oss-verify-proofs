(*              (the RDI text's projections, item (c),           ): BSLIBV0's held-bits half. A deflate_core_g result
   at INIT_STATE or GZIP_STATE came out of the front's early returns (f1's checks, f2's pending flush or its
   BUF_ERROR), which only lower bi_valid (bi_flush) or leave it alone: the header states always leave INIT / GZIP (the
   zlib header sets BUSY, the gzip header BUSY or EXTRA, the record states NAME / COMMENT / HCRC / BUSY), f2 hands the
   blocks a FINISH state or none, and the blocks and the tail keep the status or set FINISH. So
   `status (result) in {INIT, GZIP} -> bi_valid (result) <= bi_valid (input)`. Status is pushed through each step
   by generalizing it from the inside out, as ZdRdiDeflLfU does for last_flush. Model level, image free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSetters DeflateGz
  RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5 DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqDeflateU.
Import ListNotations.
Local Open Scope Z_scope.

Definition NIG (t : deflate_state) : Prop := ds_status t <> INIT_STATE /\ ds_status t <> GZIP_STATE.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac ifsE := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => let B := fresh "B" in destruct b eqn:B end end).
Local Ltac stconst := unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE,
  FINISH_STATE in *.

(*             speed: status through set_last_flush and bi_flush as lemmas (g10: st_fp's ifs over the zeta-expanded,
   fully unfolded body 3.3 s u; st_extra_loop's exact X unfolded xtrip to see through set_last_flush, 5.3 s + Qed 5.0 s) *)
Lemma st_slf : forall s v, ds_status (set_last_flush s v) = ds_status s.
Proof. intros s v. reflexivity. Qed.
Lemma st_bif : forall s, ds_status (bi_flush s) = ds_status s.
Proof. intros s. unfold bi_flush. ifs; reflexivity. Qed.

Lemma st_fp : forall s, ds_status (flush_pending s) = ds_status s.
Proof.
  intros s. rewrite <- (st_bif s). unfold flush_pending, tr_flush_bits. cbv zeta.
  generalize (bi_flush s) as s1. intros s1. ifs; reflexivity.
Qed.

(** status through the header steps, from the inside out (as ZdRdiDeflLfU's lfgen) *)
Local Ltac stgen T E := let H := fresh "S" in pose proof E as H; revert H; generalize T; intros ? ?.
Local Ltac stg1 := match goal with
  | |- context [flush_pending ?x] => is_var x; stgen (flush_pending x) (st_fp x)
  | |- context [hcrc_update ?g ?x ?b] => is_var x; stgen (hcrc_update g x b) (ZdHdrpU.hp_hc_st g x b)
  | |- context [puts ?x ?l] => is_var x; stgen (puts x l) (ZdHdrpU.hp_puts_st l x)
  | |- context [set_status ?x ?v] => is_var x; stgen (set_status x v) (eq_refl : ds_status (set_status x v) = v)
  | |- context [copy_extra ?g ?x ?n] => is_var x;
      stgen (copy_extra g x n) (eq_refl : ds_status (copy_extra g x n) = ds_status x)
  | |- context [?F ?x ?v] => is_var x;
      lazymatch F with
      | set_last_flush => idtac | set_strm => idtac | set_gzindex => idtac | set_pending => idtac
      | set_pending_buf => idtac | set_wrap => idtac | put_byte => idtac | putShortMSB => idtac | crc_pending => idtac
      end;
      stgen (F x v) (eq_refl : ds_status (F x v) = ds_status x)
  end.
Local Ltac stgo := repeat stg1; cbn [fst snd] in *; stconst; lia.
Local Ltac stcase := repeat (cbv beta iota; match goal with
  | |- context [if ?b then ?x else _] =>
      lazymatch b with true => fail | false => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct b
        | (_ * _)%type => destruct b
        end end
  | |- context [match ?o with Some _ => ?x | None => _ end] =>
      lazymatch o with Some _ => fail | None => fail | _ =>
        lazymatch type of x with
        | deflate_state => destruct o
        | (_ * _)%type => destruct o
        end end
  end).

Lemma st_zlib : forall s, ds_status (fst (deflate_zlib_header s)) = BUSY_STATE.
Proof. intros s. unfold deflate_zlib_header. cbv zeta. stcase; stgo. Qed.

Lemma st_gzg : forall gzh s, ds_status (fst (deflate_gzip_header_g gzh s)) = BUSY_STATE \/
                             ds_status (fst (deflate_gzip_header_g gzh s)) = EXTRA_STATE.
Proof. intros gzh s. unfold deflate_gzip_header_g, deflate_gzip_header. cbv zeta. stcase; stgo. Qed.

Lemma st_xtrip : forall gzh s beg c, ds_status (DeflateDeqGz.xtrip gzh s beg c) = ds_status s.
Proof. intros. unfold DeflateDeqGz.xtrip. cbv zeta. stgo. Qed.

Lemma st_extra_loop : forall f gzh s beg lft, ds_status (ZdHdrpApiU.hel_st (extra_loop f gzh s beg lft)) = ds_status s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [reflexivity |]. rewrite DeflateDeqGz.extra_loop_S.
  destruct (_ <? _); [| reflexivity].
  pose proof (st_xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) as X.
  destruct (negb _); cbn [ZdHdrpApiU.hel_st]; [rewrite st_slf; exact X | rewrite IH; exact X].
Qed.

Lemma st_str_pre : forall gzh s beg, ds_status (fst (fst (DeflateDeqGz.str_pre gzh s beg))) = ds_status s.
Proof. intros. unfold DeflateDeqGz.str_pre. stcase; stgo. Qed.

Lemma st_str_loop : forall f gzh str s beg, ds_status (ZdHdrpApiU.hsl_st (str_loop f gzh str s beg)) = ds_status s.
Proof.
  induction f as [|f IH]; intros gzh str s beg; [reflexivity |]. rewrite DeflateDeqGz.str_loop_S.
  pose proof (st_str_pre gzh s beg) as P.
  destruct (DeflateDeqGz.str_pre gzh s beg) as [[a b] c]. cbn [fst] in P. cbv beta iota.
  destruct c; [exact P |].
  destruct (_ =? 0); cbn [ZdHdrpApiU.hsl_st]; [exact P | rewrite IH; exact P].
Qed.

(** each record state keeps the status or moves it to the next one *)
Lemma st_extra : forall gzh s, ds_status (fst (deflate_extra_state gzh s)) = ds_status s \/
                               ds_status (fst (deflate_extra_state gzh s)) = NAME_STATE.
Proof.
  intros gzh s. unfold deflate_extra_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_extra gzh); [| right; reflexivity]. cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (st_extra_loop f gzh s b l) as L; destruct (extra_loop f gzh s b l) as [[[t b1] l1] | t] end;
    cbn [fst ZdHdrpApiU.hel_st] in L |- *; [right; reflexivity | left; exact L].
Qed.

Lemma st_name : forall gzh s, ds_status (fst (deflate_name_state gzh s)) = ds_status s \/
                              ds_status (fst (deflate_name_state gzh s)) = COMMENT_STATE.
Proof.
  intros gzh s. unfold deflate_name_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_name gzh); [| right; reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (st_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *; [right; reflexivity | left; exact L].
Qed.

Lemma st_comment : forall gzh s, ds_status (fst (deflate_comment_state gzh s)) = ds_status s \/
                                 ds_status (fst (deflate_comment_state gzh s)) = HCRC_STATE.
Proof.
  intros gzh s. unfold deflate_comment_state. destruct (negb _); [left; reflexivity |].
  destruct (gzh_comment gzh); [| right; reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (st_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst ZdHdrpApiU.hsl_st] in L |- *; [right; reflexivity | left; exact L].
Qed.

Lemma st_hcrc : forall gzh s, ds_status (fst (deflate_hcrc_state gzh s)) = ds_status s \/
                              ds_status (fst (deflate_hcrc_state gzh s)) = BUSY_STATE.
Proof.
  intros gzh s. destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|E].
  2: { rewrite (DeflateDeqGz.hcrc_state_other gzh s E). left; reflexivity. }
  rewrite (DeflateDeqGz.hcrc_state_eq gzh s E).
  unfold DeflateDeqGz.hcrc_ph1, DeflateDeqGz.hcrc_ph2, DeflateDeqGz.hcrc_room, DeflateDeqGz.hcrc_put, need_room.
  stcase; stgo.
Qed.

Lemma nig_fx : forall gzh s, NIG s -> NIG (fst (from_extra gzh s)).
Proof.
  intros gzh s N. unfold from_extra, from_name, from_comment, NIG in *.
  pose proof (st_extra gzh s) as A. destruct (deflate_extra_state gzh s) as [a [rc|]]; cbn [fst] in A |- *;
    [stconst; lia |].
  assert (Na : ds_status a <> INIT_STATE /\ ds_status a <> GZIP_STATE) by (stconst; lia). clear A N.
  pose proof (st_name gzh a) as B. destruct (deflate_name_state gzh a) as [b [rc|]]; cbn [fst] in B |- *;
    [stconst; lia |].
  assert (Nb : ds_status b <> INIT_STATE /\ ds_status b <> GZIP_STATE) by (stconst; lia). clear B Na.
  pose proof (st_comment gzh b) as C. destruct (deflate_comment_state gzh b) as [c [rc|]]; cbn [fst] in C |- *;
    [stconst; lia |].
  pose proof (st_hcrc gzh c) as D. stconst; lia.
Qed.

(** the header states never end at INIT or GZIP *)
Lemma nig_f3g : forall gzh s, NIG (fst (f3g_spec gzh s)).
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    set (s0 := if b then set_status s BUSY_STATE else s) in *
  end.
  clearbody s0.
  destruct (ds_status s0 =? INIT_STATE) eqn:I0; cbv beta iota.
  - pose proof (st_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *.
    + unfold NIG. stconst; lia.
    + assert (G : (ds_status a =? GZIP_STATE) = false) by (rewrite A; reflexivity). rewrite G. cbv beta iota.
      apply nig_fx. unfold NIG. stconst; lia.
  - destruct (ds_status s0 =? GZIP_STATE) eqn:G0; cbv beta iota.
    + pose proof (st_gzg gzh s0) as B. destruct (deflate_gzip_header_g gzh s0) as [b [rc|]]; cbn [fst] in B |- *.
      * unfold NIG. stconst; lia.
      * apply nig_fx. unfold NIG. stconst; lia.
    + apply nig_fx. unfold NIG. apply Z.eqb_neq in I0. apply Z.eqb_neq in G0. split; assumption.
Qed.

(** bi_valid only falls through bi_flush, so through flush_pending *)
Lemma bv_fp : forall s, 0 <= ds_bi_valid s -> ds_bi_valid (flush_pending s) <= ds_bi_valid s.
Proof.
  intros s H.
  assert (B : ds_bi_valid (bi_flush s) <= ds_bi_valid s).
  { unfold bi_flush. destruct (Z.eqb_spec (ds_bi_valid s) 16); cbn [ds_bi_valid set_bi_valid]; [lia |].
    destruct (Z.leb_spec 8 (ds_bi_valid s)); cbn [ds_bi_valid set_bi_valid set_bi_buf put_byte set_pending
      set_pending_buf]; lia. }
  assert (E : ds_bi_valid (flush_pending s) = ds_bi_valid (bi_flush s)).
  { unfold flush_pending, tr_flush_bits. cbv zeta. generalize (bi_flush s). intros t. ifs; reflexivity. }
  rewrite E. exact B.
Qed.

Lemma f1_bv : forall s f a c, f1_spec s f = Some (a, c) -> ds_bi_valid a = ds_bi_valid s.
Proof.
  intros s f a c F1. revert F1. unfold f1_spec, err_return.
  ifs; intros F1; try discriminate F1; injection F1 as <- <-; reflexivity.
Qed.

Lemma f2_bv : forall s f a c, f2_spec s f = F2Ret a c -> 0 <= ds_bi_valid s -> ds_bi_valid a <= ds_bi_valid s.
Proof.
  intros s f a c F2 H. revert F2. unfold f2_spec, err_return. cbv zeta.
  pose proof (bv_fp (set_last_flush s f) H) as FP.
  ifsE; intros F2; try discriminate F2; injection F2 as <- <-;
    cbn [ds_bi_valid set_last_flush set_strm] in *; lia.
Qed.

Lemma f2_fin_st : forall s f a, f2_spec s f = F2Fin a -> ds_status a = FINISH_STATE.
Proof.
  intros s f a. unfold f2_spec, err_return. cbv zeta. ifsE; intros E; try discriminate E.
  all: injection E as <-; apply Z.eqb_eq; assumption.
Qed.

(** a deflate_core_g result at INIT / GZIP holds no more bits than the input *)
Theorem ibv_core_g : forall gzh s f, 0 <= ds_bi_valid s ->
  ds_status (fst (deflate_core_g gzh s f)) = INIT_STATE \/ ds_status (fst (deflate_core_g gzh s f)) = GZIP_STATE ->
  ds_bi_valid (fst (deflate_core_g gzh s f)) <= ds_bi_valid s
  /\ (ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE).
Proof.
  intros gzh s f B0 ST. rewrite deflate_core_g_front in ST |- *. unfold front_spec_g in ST |- *.
  destruct (f1_spec s f) as [[a c]|] eqn:F1; cbv beta iota in ST |- *.
  - cbn [fst] in ST |- *. rewrite (f1_bv s f a c F1).
    destruct (ZdDeqDeflateU.f1_ret_keep s f a c F1) as (Sa & _). rewrite Sa in ST. split; [lia | exact ST].
  - destruct (f2_spec s f) as [a c | a | a] eqn:F2; cbv beta iota in ST |- *.
    + cbn [fst] in ST |- *. split; [exact (f2_bv s f a c F2 B0) |].
      pose proof (ZdHdrpApiU.hpk_f2 s f) as W2. rewrite F2 in W2. cbn [ZdHdrpApiU.f2_st'] in W2.
      rewrite (ZdHdrpU.hp_st _ _ W2) in ST. exact ST.
    + exfalso. pose proof (nig_f3g gzh a) as N3.
      destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in N3; cbv beta iota in ST.
      * cbn [fst] in ST. unfold NIG in N3. tauto.
      * unfold blocks_or_idle in ST. unfold NIG in N3.
        destruct (blocks_cond b f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta iota in ST.
        -- pose proof (ZdDeflResGU.blocks_body_P (fun st => st <> INIT_STATE /\ st <> GZIP_STATE) b f
                         ltac:(cbv beta; stconst; lia) N3) as NB.
           destruct (blocks_body b f) as [c1 [rc|]]; cbn [fst] in NB, ST; cbv beta iota in ST.
           ++ cbn [fst] in ST. tauto.
           ++ rewrite ZdDeqDeflateU.tail_status in ST. tauto.
        -- cbn [fst] in ST. tauto.
        -- rewrite ZdDeqDeflateU.tail_status in ST. tauto.
    + exfalso. pose proof (f2_fin_st s f a F2) as FS.
      unfold blocks_or_idle in ST.
      destruct (blocks_cond a f); [| destruct (f =? Z_NO_FLUSH)]; cbv beta iota in ST.
      * pose proof (ZdDeflResGU.blocks_body_P (fun st => st = FINISH_STATE) a f eq_refl FS) as NB.
        destruct (blocks_body a f) as [c1 [rc|]]; cbn [fst] in NB, ST; cbv beta iota in ST.
        -- cbn [fst] in ST. rewrite NB in ST. stconst; lia.
        -- rewrite ZdDeqDeflateU.tail_status, NB in ST. stconst; lia.
      * cbn [fst] in ST. rewrite FS in ST. stconst; lia.
      * rewrite ZdDeqDeflateU.tail_status, FS in ST. stconst; lia.
Qed.
