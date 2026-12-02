(*              (Part D E15 M2,           ): the DEF slot fact beside HDRP, call by call, at the model level.
   [DEFF hn gzh ds]: HDRP for the stream's record; a gzip stream's handle records a gzip windowBits
   (|wrap| = 2 -> 15 < WB_OF hn); a gzip stream whose handle has no DEF_USED is at INIT or GZIP. For the library calls
   of the driver's K_DEF arms:
   - deflate() / deflateParams(): HDRP kept (ZdHdrpU), |wrap| kept, and the arms set DEF_USED;
   - deflateReset / deflateResetKeep: on Z_OK INIT or GZIP (gzip: wrap 2), |wrap| and gzhead kept; otherwise only the
     z_stream changes;
   - deflateSetHeader: any new record, given the arm's reset rule (DEF_USED clear or WB_OF <= 15 when it does not reset);
   - deflatePrime / deflateTune / deflateSetDictionary, and deflateCopy's state: the header key kept.
   deflateInit2 is not here yet.
   r8 (       ,             's              ; ZtInvU r8): DEFF's third conjunct drops `ds_wrap ds = 2 ->`, so a
   stream whose handle has no DEF_USED is at INIT or GZIP at every wrap. No proof here read the premise except
   DEFF_header's, which now reads the conjunct directly. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters DeflateParams DeflateGz
  DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeqCore DeflateDeqGz DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateHpk DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU ZdHdrpU.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).
Local Ltac cst_in C := cbv in C; discriminate C.

(* ===================================================================== *)
(** ** Projections *)
(* ===================================================================== *)

Lemma wr_putShortMSB : forall y b, ds_wrap (putShortMSB y b) = ds_wrap y. Proof. intros; reflexivity. Qed.

#[local] Hint Rewrite pj_wrap_status pj_wrap_gzindex pj_wrap_last_flush pj_wrap_pending pj_wrap_pending_buf pj_wrap_strm
  pj_wrap_copy_extra pj_wrap_crc_pending pb_wrap wr_putShortMSB hp_fp_wr hp_hc_wr hp_h0_wr hp_puts_wr : hadb.

Lemma hpk_set_strm : forall y v, hpk (set_strm y v) = hpk y. Proof. intros; reflexivity. Qed.
Lemma hpk_set_lookahead : forall y v, hpk (set_lookahead y v) = hpk y. Proof. intros; reflexivity. Qed.
Lemma hpk_set_prev_length : forall y v, hpk (set_prev_length y v) = hpk y. Proof. intros; reflexivity. Qed.
Lemma hpk_set_match_length : forall y v, hpk (set_match_length y v) = hpk y. Proof. intros; reflexivity. Qed.
Lemma hpk_set_match_available : forall y v, hpk (set_match_available y v) = hpk y. Proof. intros; reflexivity. Qed.
Lemma hpk_tr_init : forall y, hpk (tr_init y) = hpk y. Proof. intros; reflexivity. Qed.

#[local] Hint Rewrite hpk_flush_pending hpk_tr_align hpk_tr_stored_block hpk_clear_hash hpk_fill_window
  hpk_slf hpk_sss hpk_sbs hpk_sins hpk_set_strm hpk_set_lookahead hpk_set_prev_length hpk_set_match_length
  hpk_set_match_available : hkdb2.

Lemma hpk_lm_init : forall y, hpk (lm_init y) = hpk y.
Proof.
  intros y. unfold lm_init. cbv zeta. destruct (configuration_table _) as [[[g l] n] c].
  transitivity (hpk (clear_hash (set_window_size y (2 * ds_w_size y)))).
  - generalize (clear_hash (set_window_size y (2 * ds_w_size y))) as z. intros z. abstract reflexivity.
  - rewrite hpk_clear_hash. reflexivity.
Qed.

(* ===================================================================== *)
(** ** A new record *)
(* ===================================================================== *)

(** a state with the same status and wrap as one with HDRP: HDRP for any record, when the stream is not gzip or is at
    INIT / GZIP (deflateSetHeader's case) *)
Lemma HDRP_rec : forall gzh gzh' s s', HDRP gzh s -> ds_status s' = ds_status s -> ds_wrap s' = ds_wrap s ->
  (ds_wrap s = 2 -> ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE) -> HDRP gzh' s'.
Proof.
  intros gzh gzh' s s' (HA & _) S W F. destruct (Z.eq_dec (ds_wrap s) 2) as [W2|W2].
  - destruct (F W2) as [I|G]; [apply HDRP_init; congruence | apply HDRP_gzip; congruence].
  - apply HDRP_vac. unfold nhdr. rewrite S.
    split; [intros E; apply W2; apply HA; left; exact E |].
    split; [intros E; apply W2; apply HA; right; left; exact E |].
    split; [intros E; apply W2; apply HA; right; right; left; exact E |].
    split; [intros E; apply W2; apply HA; right; right; right; left; exact E |].
    intros E; apply W2; apply HA; right; right; right; right; exact E.
Qed.

(* ===================================================================== *)
(** ** deflateReset / deflateResetKeep *)
(* ===================================================================== *)

Definition RESET_OK (s s' : deflate_state) : Prop :=
  (ds_status s' = INIT_STATE \/ (ds_status s' = GZIP_STATE /\ ds_wrap s' = 2))
  /\ Z.abs (ds_wrap s') = Z.abs (ds_wrap s) /\ ds_gzhead s' = ds_gzhead s.

Lemma resetkeep_ok : forall s,
  (snd (deflateResetKeep s) = Z_OK /\ RESET_OK s (fst (deflateResetKeep s)))
  \/ (snd (deflateResetKeep s) = Z_STREAM_ERROR /\ fst (deflateResetKeep s) = s).
Proof.
  intros s. unfold deflateResetKeep.
  destruct (deflateStateCheck s); [right; split; reflexivity |].
  left. cbv zeta. cbn [fst snd]. split; [reflexivity |]. unfold RESET_OK.
  rewrite (hp_st _ _ (hpk_tr_init _)), (hp_wr _ _ (hpk_tr_init _)), (hp_gh _ _ (hpk_tr_init _)).
  cbn [ds_status ds_wrap ds_gzhead set_last_flush set_strm set_status set_wrap set_pending set_pending_out].
  destruct (Z.ltb_spec (ds_wrap s) 0) as [N|N];
    cbn [ds_status ds_wrap ds_gzhead set_last_flush set_strm set_status set_wrap set_pending set_pending_out];
    match goal with |- context [?x =? 2] => destruct (Z.eqb_spec x 2) as [E|E] end;
    (split; [first [left; reflexivity | right; split; [reflexivity | exact E]] | split; [lia | reflexivity]]).
Qed.

Lemma reset_ok : forall s,
  (snd (deflateReset s) = Z_OK /\ RESET_OK s (fst (deflateReset s)))
  \/ (snd (deflateReset s) = Z_STREAM_ERROR /\ fst (deflateReset s) = s).
Proof.
  intros s. unfold deflateReset. pose proof (resetkeep_ok s) as R.
  destruct (deflateResetKeep s) as [s1 r1]. cbn [fst snd] in R |- *.
  destruct R as [(E & (S & W & G)) | (E & E1)]; subst r1.
  - rewrite Z.eqb_refl. cbn [fst snd]. left. split; [reflexivity |]. unfold RESET_OK.
    rewrite (hp_st _ _ (hpk_lm_init s1)), (hp_wr _ _ (hpk_lm_init s1)), (hp_gh _ _ (hpk_lm_init s1)).
    exact (conj S (conj W G)).
  - change (Z_STREAM_ERROR =? Z_OK) with false. cbn [fst snd]. right. split; [reflexivity | exact E1].
Qed.

(** the driver's calls: on Z_OK INIT / GZIP; otherwise only the z_stream changed *)
Lemma reset_m_ok : forall s zc,
  (zr_rc (snd (deflateReset_m s zc)) = Z_OK /\ RESET_OK s (fst (deflateReset_m s zc)))
  \/ (zr_rc (snd (deflateReset_m s zc)) = Z_STREAM_ERROR /\ fst (deflateReset_m s zc) = set_strm s (cstrm_of_call zc)).
Proof.
  intros s zc. unfold deflateReset_m. pose proof (reset_ok (set_strm s (cstrm_of_call zc))) as R.
  destruct (deflateReset (set_strm s (cstrm_of_call zc))) as [s1 r1]. cbn [fst snd zr_rc zret_of_cs] in R |- *.
  destruct R as [(E & R) | (E & E1)]; [left | right]; split; [exact E | exact R | exact E | exact E1].
Qed.

Lemma resetkeep_m_ok : forall s zc,
  (zr_rc (snd (deflateResetKeep_m s zc)) = Z_OK /\ RESET_OK s (fst (deflateResetKeep_m s zc)))
  \/ (zr_rc (snd (deflateResetKeep_m s zc)) = Z_STREAM_ERROR
      /\ fst (deflateResetKeep_m s zc) = set_strm s (cstrm_of_call zc)).
Proof.
  intros s zc. unfold deflateResetKeep_m. pose proof (resetkeep_ok (set_strm s (cstrm_of_call zc))) as R.
  destruct (deflateResetKeep (set_strm s (cstrm_of_call zc))) as [s1 r1]. cbn [fst snd zr_rc zret_of_cs] in R |- *.
  destruct R as [(E & R) | (E & E1)]; [left | right]; split; [exact E | exact R | exact E | exact E1].
Qed.

(* ===================================================================== *)
(** ** deflateSetHeader, deflatePrime, deflateTune, deflateSetDictionary, deflateCopy's state *)
(* ===================================================================== *)

Lemma setheader_facts : forall s hid, ds_status (fst (deflateSetHeader_m s hid)) = ds_status s
  /\ ds_wrap (fst (deflateSetHeader_m s hid)) = ds_wrap s /\ ds_gzindex (fst (deflateSetHeader_m s hid)) = ds_gzindex s.
Proof. intros s hid. unfold deflateSetHeader_m. destruct (_ || _); repeat split; reflexivity. Qed.

Lemma hpk_prime_loop : forall f s bits value, hpk (deflatePrime_loop f s bits value) = hpk s.
Proof.
  induction f as [|f IH]; intros s bits value; [reflexivity |]. cbn [deflatePrime_loop]. cbv zeta.
  destruct (_ =? 0); [| rewrite IH]; unfold tr_flush_bits; rewrite hpk_bi_flush; reflexivity.
Qed.

Lemma hpk_prime : forall s bits value, hpk (fst (deflatePrime_m s bits value)) = hpk s.
Proof.
  intros s bits value. unfold deflatePrime_m.
  destruct (deflateStateCheck s); [reflexivity |]. destruct (_ || _ || _); [reflexivity |].
  cbn [fst]. apply hpk_prime_loop.
Qed.

Lemma hpk_tune : forall s g l n c, hpk (fst (deflateTune_m s g l n c)) = hpk s.
Proof. intros. unfold deflateTune_m. destruct (deflateStateCheck s); reflexivity. Qed.

Lemma hpk_setdict_inner : forall f s str n, hpk (fst (setdict_inner f s str n)) = hpk s.
Proof.
  induction f as [|f IH]; intros s str n; [reflexivity |]. cbn [setdict_inner]. cbv zeta.
  destruct (negb _); [rewrite IH |]; reflexivity.
Qed.

Lemma hpk_setdict_outer : forall f s, hpk (setdict_outer f s) = hpk s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity |]. cbn [setdict_outer].
  destruct (MIN_MATCH <=? ds_lookahead s); [| reflexivity]. cbv zeta.
  match goal with |- context [setdict_inner ?f0 s ?a ?b] =>
    pose proof (hpk_setdict_inner f0 s a b) as I; destruct (setdict_inner f0 s a b) as [x y] end.
  cbn [fst] in I. rewrite IH, hpk_fill_window. transitivity (hpk x); [reflexivity | exact I].
Qed.

#[local] Hint Rewrite hpk_setdict_outer : hkdb2.

(** a state that has HDRP's key of [set_wrap Y 0], with [Y]'s wrap put back, has [Y]'s key *)
Lemma hpk_wrap_back : forall X Y w, hpk X = hpk (set_wrap Y 0) -> w = ds_wrap Y -> hpk (set_wrap X w) = hpk Y.
Proof.
  intros X Y w H E. pose proof (hp_st _ _ H) as A. pose proof (hp_gh _ _ H) as B. pose proof (hp_gi _ _ H) as C.
  unfold hpk. cbn [ds_status ds_wrap ds_gzhead ds_gzindex set_wrap] in A, B, C |- *. rewrite A, B, C, E. reflexivity.
Qed.

Lemma hpk_setdict : forall s zc d, hpk (fst (deflateSetDictionary_m s zc d)) = hpk s.
Proof.
  intros s zc d. unfold deflateSetDictionary_m. cbv zeta.
  transitivity (hpk (set_strm s (cstrm_of_call zc))); [| reflexivity].
  ifs; cbn [fst]; try reflexivity.
  all: apply hpk_wrap_back; [autorewrite with hkdb2; reflexivity | reflexivity].
Qed.

(** deflateCopy's new state is the source with its five blocks replaced *)
Lemma hpk_copy_shape : forall s b0 w p h b,
  hpk (set_pending_buf_blk (set_head_blk (set_prev_blk (set_window_blk (set_self_blk s b0) w) p) h) b) = hpk s.
Proof. intros; reflexivity. Qed.

(* ===================================================================== *)
(** ** |wrap| through deflate() and deflateParams() *)
(* ===================================================================== *)

Lemma wr_zlib : forall s, ds_wrap (fst (deflate_zlib_header s)) = ds_wrap s.
Proof. intros s. unfold deflate_zlib_header. cbv zeta.
  (*      speed (         ): the 32 independent case goals of ifs in two sentences (was one: 2.2-2.4 s u) *)
  ifs. all: cbn [fst].
  1-16: autorewrite with hadb; reflexivity.
  all: autorewrite with hadb; reflexivity.
Qed.

Lemma wr_gzip0 : forall s, ds_wrap (fst (deflate_gzip_header s)) = ds_wrap s.
Proof. intros s. unfold deflate_gzip_header. cbv zeta. destruct (negb _); cbn [fst]; autorewrite with hadb; reflexivity. Qed.

Lemma wr_gzg : forall gzh s, ds_wrap (fst (deflate_gzip_header_g gzh s)) = ds_wrap s.
Proof.
  intros gzh s. destruct (Z.eq_dec (ds_gzhead s) 0) as [Z0|Z0].
  - rewrite (deflate_gzip_header_g_null gzh s Z0). apply wr_gzip0.
  - rewrite (gzip_header_g_eq gzh s Z0). cbn [fst]. autorewrite with hadb. reflexivity.
Qed.

Definition hel_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (t, _, _) => t | inr t => t end.
Definition hsl_st (r : (deflate_state * Z) + deflate_state) : deflate_state :=
  match r with inl (t, _) => t | inr t => t end.

Lemma wr_extra_loop : forall f gzh s beg lft, ds_wrap (hel_st (extra_loop f gzh s beg lft)) = ds_wrap s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [reflexivity |]. rewrite DeflateDeqGz.extra_loop_S.
  destruct (_ <? _); [| reflexivity].
  destruct (hp_xtrip gzh s beg (wrap32 (ds_pending_buf_size s - ds_pending s))) as (_ & Xwr & _).
  destruct (negb _); cbn [hel_st]; [autorewrite with hadb; exact Xwr | rewrite IH; exact Xwr].
Qed.

Lemma wr_str_loop : forall f gzh str s beg, ds_wrap (hsl_st (str_loop f gzh str s beg)) = ds_wrap s.
Proof.
  induction f as [|f IH]; intros gzh str s beg; [reflexivity |]. rewrite DeflateDeqGz.str_loop_S.
  pose proof (hp_wr _ _ (hp_str_pre gzh s beg)) as P.
  destruct (str_pre gzh s beg) as [[a b] c]. cbn [fst] in P. cbv beta iota.
  destruct c; [exact P |].
  destruct (_ =? 0); cbn [hsl_st]; [autorewrite with hadb; exact P | rewrite IH; autorewrite with hadb; exact P].
Qed.

Lemma wr_extra : forall gzh s, ds_wrap (fst (deflate_extra_state gzh s)) = ds_wrap s.
Proof.
  intros gzh s. unfold deflate_extra_state. destruct (negb _); [reflexivity |].
  destruct (gzh_extra gzh); [| reflexivity]. cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (wr_extra_loop f gzh s b l) as L; destruct (extra_loop f gzh s b l) as [[[t b1] l1] | t] end;
    cbn [fst hel_st] in L |- *; autorewrite with hadb; exact L.
Qed.

Lemma wr_name : forall gzh s, ds_wrap (fst (deflate_name_state gzh s)) = ds_wrap s.
Proof.
  intros gzh s. unfold deflate_name_state. destruct (negb _); [reflexivity |].
  destruct (gzh_name gzh); [| reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (wr_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst hsl_st] in L |- *; autorewrite with hadb; exact L.
Qed.

Lemma wr_comment : forall gzh s, ds_wrap (fst (deflate_comment_state gzh s)) = ds_wrap s.
Proof.
  intros gzh s. unfold deflate_comment_state. destruct (negb _); [reflexivity |].
  destruct (gzh_comment gzh); [| reflexivity]. cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (wr_str_loop f gzh str s b) as L; destruct (str_loop f gzh str s b) as [[t b1] | t] end;
    cbn [fst hsl_st] in L |- *; autorewrite with hadb; exact L.
Qed.

Lemma wr_hcrc : forall gzh s, ds_wrap (fst (deflate_hcrc_state gzh s)) = ds_wrap s.
Proof.
  intros gzh s. destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|E].
  2: { rewrite (hcrc_state_other gzh s E). reflexivity. }
  rewrite (hcrc_state_eq gzh s E). unfold hcrc_ph1, hcrc_ph2, hcrc_room, hcrc_put, need_room.
  ifs; cbn [fst]; autorewrite with hadb; reflexivity.
Qed.

Lemma wr_fx : forall gzh s, ds_wrap (fst (from_extra gzh s)) = ds_wrap s.
Proof.
  intros gzh s. unfold from_extra, from_name, from_comment.
  pose proof (wr_extra gzh s) as A. destruct (deflate_extra_state gzh s) as [a [rc|]]; cbn [fst] in A |- *; [exact A |].
  pose proof (wr_name gzh a) as B. destruct (deflate_name_state gzh a) as [b [rc|]]; cbn [fst] in B |- *; [congruence |].
  pose proof (wr_comment gzh b) as C. destruct (deflate_comment_state gzh b) as [c [rc|]]; cbn [fst] in C |- *;
    [congruence |].
  rewrite wr_hcrc. congruence.
Qed.

Lemma wr_f3g : forall gzh s, ds_wrap (fst (f3g_spec gzh s)) = ds_wrap s.
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  match goal with |- context [if ?b then set_status s BUSY_STATE else s] =>
    assert (W0 : ds_wrap (if b then set_status s BUSY_STATE else s) = ds_wrap s) by (destruct b; reflexivity);
    set (s0 := if b then set_status s BUSY_STATE else s) in *
  end.
  clearbody s0. destruct (ds_status s0 =? INIT_STATE); cbv beta iota.
  - pose proof (wr_zlib s0) as A. destruct (deflate_zlib_header s0) as [a [rc|]]; cbn [fst] in A |- *; [congruence |].
    destruct (ds_status a =? GZIP_STATE); cbv beta iota.
    + pose proof (wr_gzg gzh a) as B. destruct (deflate_gzip_header_g gzh a) as [b [rc|]]; cbn [fst] in B |- *;
        [congruence |]. rewrite wr_fx. congruence.
    + rewrite wr_fx. congruence.
  - destruct (ds_status s0 =? GZIP_STATE); cbv beta iota.
    + pose proof (wr_gzg gzh s0) as B. destruct (deflate_gzip_header_g gzh s0) as [b [rc|]]; cbn [fst] in B |- *;
        [congruence |]. rewrite wr_fx. congruence.
    + rewrite wr_fx. congruence.
Qed.

Lemma hpk_f1 : forall s flush a c, f1_spec s flush = Some (a, c) -> hpk a = hpk s.
Proof.
  intros s flush a c F1. revert F1. unfold f1_spec, err_return.
  ifs; intros F1; try discriminate F1; injection F1 as <- <-; reflexivity.
Qed.

Definition f2_st' (o : f2_out) : deflate_state := match o with F2Ret a _ => a | F2Hdr a => a | F2Fin a => a end.
Definition fo_st' (o : front_out) : deflate_state :=
  match o with FrontRet a _ => a | FrontBlocks a => a | FrontIdle a => a end.

Lemma hpk_f2 : forall s flush, hpk (f2_st' (f2_spec s flush)) = hpk s.
Proof. intros s flush. unfold f2_spec, err_return. cbv zeta. ifs; cbn [f2_st']; autorewrite with hkdb2; reflexivity. Qed.

Lemma wr_front : forall gzh s flush, ds_wrap (fo_st' (front_spec_g gzh s flush)) = ds_wrap s.
Proof.
  intros gzh s flush. unfold front_spec_g.
  destruct (f1_spec s flush) as [[a c]|] eqn:F1.
  - cbn [fo_st']. exact (hp_wr _ _ (hpk_f1 s flush a c F1)).
  - pose proof (hpk_f2 s flush) as W2. destruct (f2_spec s flush) as [a c | a | a]; cbn [f2_st'] in W2.
    + exact (hp_wr _ _ W2).
    + pose proof (wr_f3g gzh a) as W3. destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in W3; cbn [fo_st'].
      * rewrite W3. exact (hp_wr _ _ W2).
      * unfold blocks_or_idle. destruct (blocks_cond b flush); [| destruct (flush =? Z_NO_FLUSH)]; cbn [fo_st'];
          rewrite W3; exact (hp_wr _ _ W2).
    + unfold blocks_or_idle. destruct (blocks_cond a flush); [| destruct (flush =? Z_NO_FLUSH)]; cbn [fo_st'];
        exact (hp_wr _ _ W2).
Qed.

Lemma wr_blocks : forall t flush, ds_wrap (fst (blocks_body t flush)) = ds_wrap t.
Proof.
  intros t flush. unfold blocks_body.
  pose proof (hpk_run_compress_func t flush) as HA.
  destruct (run_compress_func t flush) as [a bs]. cbn [fst] in HA. cbv beta iota zeta.
  match goal with |- context [if ?b then set_status a FINISH_STATE else a] =>
    assert (WX : ds_wrap (if b then set_status a FINISH_STATE else a) = ds_wrap t)
      by (destruct b; exact (hp_wr _ _ HA));
    set (x := if b then set_status a FINISH_STATE else a) in *
  end.
  clearbody x. rewrite <- WX. apply hp_wr. ifs; cbn [fst]; autorewrite with hkdb2; reflexivity.
Qed.

Lemma wr_trailer : forall s, Z.abs (ds_wrap (fst (deflate_trailer s))) = Z.abs (ds_wrap s).
Proof.
  intros s. unfold deflate_trailer. cbv zeta.
  match goal with |- context [flush_pending ?Y] => set (x := flush_pending Y); assert (E : ds_wrap x = ds_wrap s) end.
  { subst x. rewrite hp_fp_wr. destruct (ds_wrap s =? 2); [rewrite !pb_wrap | unfold putShortMSB; rewrite !pb_wrap];
      reflexivity. }
  clearbody x. cbn [fst]. destruct (Z.ltb_spec 0 (ds_wrap x)); cbn [ds_wrap set_wrap]; lia.
Qed.

Lemma wr_tail : forall t flush, Z.abs (ds_wrap (fst (core_tail t flush))) = Z.abs (ds_wrap t).
Proof.
  intros t flush. unfold core_tail. destruct (negb _); [reflexivity |].
  destruct (_ <=? 0); [reflexivity | apply wr_trailer].
Qed.

Theorem wr_deflate_core_g : forall gzh s flush, Z.abs (ds_wrap (fst (deflate_core_g gzh s flush))) = Z.abs (ds_wrap s).
Proof.
  intros gzh s flush. rewrite deflate_core_g_front.
  pose proof (wr_front gzh s flush) as F.
  destruct (front_spec_g gzh s flush) as [t rc | t | t]; cbn [fo_st' fst] in F |- *.
  - rewrite F. reflexivity.
  - pose proof (wr_blocks t flush) as B. destruct (blocks_body t flush) as [t2 [rc|]]; cbn [fst] in B |- *.
    + rewrite B, F. reflexivity.
    + rewrite wr_tail, B, F. reflexivity.
  - rewrite wr_tail, F. reflexivity.
Qed.

Corollary wr_deflate_gm : forall gzh s zc flush, Z.abs (ds_wrap (fst (deflate_gm gzh s zc flush))) = Z.abs (ds_wrap s).
Proof.
  intros gzh s zc flush. unfold deflate_gm. cbv zeta.
  pose proof (wr_deflate_core_g gzh (set_strm s (cstrm_of_call zc)) flush) as D.
  destruct (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) flush) as [t rc]. exact D.
Qed.

Lemma wr_params_pcore : forall gzh s level strategy,
  Z.abs (ds_wrap (fst (deflateParams_pcore gzh s level strategy))) = Z.abs (ds_wrap s).
Proof.
  intros gzh s level strategy. pose proof (wr_deflate_core_g gzh s Z_BLOCK) as D.
  unfold deflateParams_pcore. cbv zeta.
  destruct (deflateStateCheck s); cbv beta iota; [reflexivity |].
  destruct (_ || _ || _ || _); cbv beta iota; [reflexivity |].
  destruct ((negb _ || negb _) && negb _); cbv beta iota.
  - destruct (deflate_core_g gzh s Z_BLOCK) as [t err]. cbn [fst] in D. cbv beta iota.
    destruct (err =? Z_STREAM_ERROR); cbv beta iota; [exact D |].
    destruct (_ || _); cbv beta iota; [exact D |].
    cbn [fst]. rewrite (hp_wr _ _ (hp_params_switch t _ strategy)). exact D.
  - cbn [fst]. rewrite (hp_wr _ _ (hp_params_switch s _ strategy)). reflexivity.
Qed.

Corollary wr_params_pm : forall gzh s zc level strategy,
  Z.abs (ds_wrap (fst (deflateParams_pm gzh s zc level strategy))) = Z.abs (ds_wrap s).
Proof.
  intros gzh s zc level strategy. unfold deflateParams_pm. cbv zeta.
  pose proof (wr_params_pcore gzh (set_strm s (cstrm_of_call zc)) level strategy) as D.
  destruct (deflateParams_pcore gzh (set_strm s (cstrm_of_call zc)) level strategy) as [t rc]. exact D.
Qed.

(* ===================================================================== *)
(** ** The DEF slot fact, arm by arm *)
(* ===================================================================== *)

Definition DEFF (hn : Z) (gzh : gz_header) (ds : deflate_state) : Prop :=
  HDRP gzh ds
  /\ (Z.abs (ds_wrap ds) = 2 -> 15 < DslZlib.WB_OF hn)
  /\ (Z.land hn DslZlib.DEF_USED = 0 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE).   (* r8: every wrap *)

Lemma used_set : forall hn, Z.land (Z.lor hn DslZlib.DEF_USED) DslZlib.DEF_USED <> 0.
Proof.
  intros hn. unfold DslZlib.DEF_USED. rewrite Z.land_lor_distr_l. change (Z.land 256 256) with 256.
  intros E. apply Z.lor_eq_0_iff in E. destruct E as [_ E]. discriminate E.
Qed.
Lemma used_clear : forall hn, Z.land (Z.land hn (Z.lnot DslZlib.DEF_USED)) DslZlib.DEF_USED = 0.
Proof.
  intros hn. unfold DslZlib.DEF_USED. rewrite <- Z.land_assoc. change (Z.land (Z.lnot 256) 256) with 0.
  apply Z.land_0_r.
Qed.
Lemma wb_set : forall hn, DslZlib.WB_OF (Z.lor hn DslZlib.DEF_USED) = DslZlib.WB_OF hn.
Proof.
  intros hn. unfold DslZlib.WB_OF, DslZlib.DEF_USED. rewrite Z.land_lor_distr_l. change (Z.land 256 255) with 0.
  rewrite Z.lor_0_r. reflexivity.
Qed.
Lemma wb_clear : forall hn, DslZlib.WB_OF (Z.land hn (Z.lnot DslZlib.DEF_USED)) = DslZlib.WB_OF hn.
Proof.
  intros hn. unfold DslZlib.WB_OF, DslZlib.DEF_USED. rewrite <- Z.land_assoc.
  change (Z.land (Z.lnot 256) 255) with 255. reflexivity.
Qed.

Lemma DEFF_hpk : forall hn gzh a b, hpk a = hpk b -> DEFF hn gzh b -> DEFF hn gzh a.
Proof.
  intros hn gzh a b E (H1 & H2 & H3). split; [exact (HDRP_hpk gzh a b E H1) |].
  rewrite (hp_wr _ _ E), (hp_st _ _ E). exact (conj H2 H3).
Qed.

(** OP_DEF_PUSH: deflate(), then DEF_USED *)
Lemma DEFF_push : forall hn gzh ds zc fl, DEFF hn gzh ds -> HIN (set_strm ds (cstrm_of_call zc)) ->
  DEFF (Z.lor hn DslZlib.DEF_USED) gzh (fst (deflate_gm gzh ds zc fl)).
Proof.
  intros hn gzh ds zc fl (H1 & H2 & H3) HI. split; [exact (HDRP_deflate_gm gzh ds zc fl H1 HI) |]. split.
  - rewrite wb_set, wr_deflate_gm. exact H2.
  - intros U. exfalso. exact (used_set hn U).
Qed.

(** OP_DEF_PARAMS: DEF_USED, then deflateParams() *)
Lemma DEFF_params : forall hn gzh ds zc level strategy, DEFF hn gzh ds -> HIN (set_strm ds (cstrm_of_call zc)) ->
  DEFF (Z.lor hn DslZlib.DEF_USED) gzh (fst (deflateParams_pm gzh ds zc level strategy)).
Proof.
  intros hn gzh ds zc level strategy (H1 & H2 & H3) HI. split; [exact (HDRP_params_pm gzh ds zc level strategy H1 HI) |].
  split.
  - rewrite wb_set, wr_params_pm. exact H2.
  - intros U. exfalso. exact (used_set hn U).
Qed.

(** the same from the call statements' post (deflate_stmtU / deflateParams_stmtU give HDRP of the result, r12) and
    |wrap| kept (wr_deflate_gm / wr_params_pm): what an arm's re-file has in hand, no HIN needed *)
Lemma DEFF_used_of : forall hn gzh ds ds', DEFF hn gzh ds -> HDRP gzh ds' -> Z.abs (ds_wrap ds') = Z.abs (ds_wrap ds) ->
  DEFF (Z.lor hn DslZlib.DEF_USED) gzh ds'.
Proof.
  intros hn gzh ds ds' (H1 & H2 & H3) H W. split; [exact H |]. split.
  - rewrite wb_set, W. exact H2.
  - intros U. exfalso. exact (used_set hn U).
Qed.

(** a reset that returned Z_OK, with DEF_USED cleared: any record *)
Lemma DEFF_reset_state : forall hn gzh gzh' ds ds', DEFF hn gzh ds -> RESET_OK ds ds' ->
  DEFF (Z.land hn (Z.lnot DslZlib.DEF_USED)) gzh' ds'.
Proof.
  intros hn gzh gzh' ds ds' (H1 & H2 & H3) (S & W & G).
  split; [destruct S as [I | (Gz & W2)]; [apply HDRP_init; exact I | apply HDRP_gzip; assumption] |]. split.
  - rewrite wb_clear, W. exact H2.
  - intros _. destruct S as [I | (Gz & _)]; [left; exact I | right; exact Gz].
Qed.

(** OP_DEF_RESET (and OP_DEF_HEADER's reset): deflateReset / deflateResetKeep, DEF_USED cleared on Z_OK *)
Lemma DEFF_reset : forall hn gzh ds zc, DEFF hn gzh ds ->
  DEFF (if zr_rc (snd (deflateReset_m ds zc)) =? Z_OK then Z.land hn (Z.lnot DslZlib.DEF_USED) else hn) gzh
    (fst (deflateReset_m ds zc)).
Proof.
  intros hn gzh ds zc D. destruct (reset_m_ok ds zc) as [(R & K) | (R & E)]; rewrite R.
  - rewrite Z.eqb_refl. exact (DEFF_reset_state hn gzh gzh ds _ D K).
  - change (Z_STREAM_ERROR =? Z_OK) with false. cbv beta iota. rewrite E. exact (DEFF_hpk hn gzh _ ds eq_refl D).
Qed.

Lemma DEFF_resetkeep : forall hn gzh ds zc, DEFF hn gzh ds ->
  DEFF (if zr_rc (snd (deflateResetKeep_m ds zc)) =? Z_OK then Z.land hn (Z.lnot DslZlib.DEF_USED) else hn) gzh
    (fst (deflateResetKeep_m ds zc)).
Proof.
  intros hn gzh ds zc D. destruct (resetkeep_m_ok ds zc) as [(R & K) | (R & E)]; rewrite R.
  - rewrite Z.eqb_refl. exact (DEFF_reset_state hn gzh gzh ds _ D K).
  - change (Z_STREAM_ERROR =? Z_OK) with false. cbv beta iota. rewrite E. exact (DEFF_hpk hn gzh _ ds eq_refl D).
Qed.

(** OP_DEF_HEADER: deflateSetHeader with a new record. The arm did not reset only when DEF_USED is clear or the
    windowBits is not gzip; a reset cleared DEF_USED *)
Lemma DEFF_header : forall hn gzh gzh' ds hid, DEFF hn gzh ds ->
  (Z.land hn DslZlib.DEF_USED = 0 \/ DslZlib.WB_OF hn <= 15) ->
  DEFF hn gzh' (fst (deflateSetHeader_m ds hid)).
Proof.
  intros hn gzh gzh' ds hid (H1 & H2 & H3) C. destruct (setheader_facts ds hid) as (S & W & _).
  assert (F : ds_wrap ds = 2 -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE).
  { intros W2. destruct C as [U | L]; [exact (H3 U) |]. exfalso.
    assert (A : Z.abs (ds_wrap ds) = 2) by (rewrite W2; reflexivity). specialize (H2 A). lia. }
  split; [exact (HDRP_rec gzh gzh' ds _ H1 S W F) |]. rewrite S, W. split; [exact H2 | exact H3].
Qed.

(** OP_DEF_PRIME / OP_DEF_TUNE / OP_DEF_SETDICT: the header key kept, the handle unchanged *)
Lemma DEFF_prime : forall hn gzh ds bits value, DEFF hn gzh ds -> DEFF hn gzh (fst (deflatePrime_m ds bits value)).
Proof. intros hn gzh ds bits value D. exact (DEFF_hpk hn gzh _ ds (hpk_prime ds bits value) D). Qed.
Lemma DEFF_tune : forall hn gzh ds g l n c, DEFF hn gzh ds -> DEFF hn gzh (fst (deflateTune_m ds g l n c)).
Proof. intros hn gzh ds g l n c D. exact (DEFF_hpk hn gzh _ ds (hpk_tune ds g l n c) D). Qed.
Lemma DEFF_setdict : forall hn gzh ds zc d, DEFF hn gzh ds -> DEFF hn gzh (fst (deflateSetDictionary_m ds zc d)).
Proof. intros hn gzh ds zc d D. exact (DEFF_hpk hn gzh _ ds (hpk_setdict ds zc d) D). Qed.

(** OP_DEF_NEW: a fresh stream (status INIT, or GZIP with wrap 2) with a handle that records its windowBits *)
Lemma DEFF_fresh : forall hn gzh s, (ds_status s = INIT_STATE \/ (ds_status s = GZIP_STATE /\ ds_wrap s = 2)) ->
  (Z.abs (ds_wrap s) = 2 -> 15 < DslZlib.WB_OF hn) -> DEFF hn gzh s.
Proof.
  intros hn gzh s S L. split; [destruct S as [I | (G & W)]; [apply HDRP_init; exact I | apply HDRP_gzip; assumption] |].
  split; [exact L |]. intros _. destruct S as [I | (G & _)]; [left; exact I | right; exact G].
Qed.

(** deflateInit2's last step (Deflate.dinit_k5): deflateReset of a state at INIT *)
Lemma DEFF_init_reset : forall hn gzh s, ds_status s = INIT_STATE -> (Z.abs (ds_wrap s) = 2 -> 15 < DslZlib.WB_OF hn) ->
  DEFF hn gzh (fst (deflateReset s)).
Proof.
  intros hn gzh s S L. apply DEFF_fresh.
  - destruct (reset_ok s) as [(_ & (S' & _ & _)) | (_ & E)]; [exact S' | rewrite E; left; exact S].
  - destruct (reset_ok s) as [(_ & (_ & W & _)) | (_ & E)]; [rewrite W; exact L | rewrite E; exact L].
Qed.

(** op_def_new stores n = wb + WB_BIAS, and deflateInit2's wrap is 2 only for wb > 15 *)
Lemma wb_of_new : forall wb, -64 <= wb < 192 -> DslZlib.WB_OF (wb + DslZlib.WB_BIAS) = wb.
Proof.
  intros wb R. unfold DslZlib.WB_OF, DslZlib.WB_BIAS.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
Qed.
Lemma di_wrap_gz : forall wb, Z.abs (di_wrap wb) = 2 -> 15 < wb.
Proof.
  intros wb. unfold di_wrap. destruct (wb <? 0); [cbn; lia |].
  destruct (Z.ltb_spec 15 wb); cbn; lia.
Qed.

(** OP_DEF_COPY: the new state with the source's handle n (its gzhead names the source's record) *)
Lemma DEFF_copy : forall hn gzh s b0 w p h b, DEFF hn gzh s ->
  DEFF hn gzh (set_pending_buf_blk (set_head_blk (set_prev_blk (set_window_blk (set_self_blk s b0) w) p) h) b).
Proof. intros hn gzh s b0 w p h b D. exact (DEFF_hpk hn gzh _ s (hpk_copy_shape s b0 w p h b) D). Qed.

(* The firewall (the CkELia / Crc6u pattern,                   ; as InflateCarrier.v): this file's Require closure sets
   zify's division flag to false (RefDeflStored9, under ZdDeqEarlyU), and the K_DEF arms that load this file for the DEF
   step lemmas saw true before (ZifyNat's value). Put it back for them; the window's effective-[lia] print checks it. *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(* The opacity firewall (ZdDeqU's pattern): DeflateDeq and its kin in this file's Require closure make the arr_*
   operations opaque for every importer; a file that loads this one for the HDRP steps unfolds them (census
   e7r7d: J6B/IbPost6 through        's A_deffU). Put them back, after this file's own proofs. *)
#[global] Transparent arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
