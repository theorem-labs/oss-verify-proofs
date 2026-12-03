(*              (Part D E15 M2,           ): deflate() with a header record keeps HDRP (spec/zmodel/DeflateHdrpDef:
   the gzip header progress lies inside the current record), and so does deflateParams' inner flush.
   - the header states one at a time: EXTRA's copy loop keeps gzindex + left at the field's length (a return from inside
     the loop leaves gzindex at most that); NAME / COMMENT's string loop keeps gzindex at most the bytes before the NUL
     (zlib's EXTRA `left = (extra_len & 0xffff) - gzindex` would wrap past the buffer, and the string loops read past the
     NUL, without these bounds);
   - their chain (       's from_extra / f3g_spec, ZdDeqEarlyU): a pass that goes on leaves no header state;
   - the call (       's deflate_core_g_front): the checks, the pending flush, the blocks and the trailer keep the header
     key [hpk] (spec/zmodel/DeflateHpk) or leave BUSY / FINISH.
   Premises at the call's entry: HDRP and [HIN] (counter ranges;        's LF gives them). [HDRP_gzp]: HDRP gives
          's [gzp] (the guard's premise). *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeqCore DeflateDeqGz DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateHpk DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU.
Import ListNotations.
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** Projections *)
(* ===================================================================== *)

Lemma hp_st : forall a b, hpk a = hpk b -> ds_status a = ds_status b.
Proof. intros a b E. exact (f_equal (fun k => fst (fst (fst k))) E). Qed.
Lemma hp_wr : forall a b, hpk a = hpk b -> ds_wrap a = ds_wrap b.
Proof. intros a b E. exact (f_equal (fun k => snd (fst (fst k))) E). Qed.
Lemma hp_gh : forall a b, hpk a = hpk b -> ds_gzhead a = ds_gzhead b.
Proof. intros a b E. exact (f_equal (fun k => snd (fst k)) E). Qed.
Lemma hp_gi : forall a b, hpk a = hpk b -> ds_gzindex a = ds_gzindex b.
Proof. intros a b E. exact (f_equal (fun k => snd k) E). Qed.

(** HDRP reads the header key only *)
Lemma HDRP_hpk : forall gzh a b, hpk a = hpk b -> HDRP gzh b -> HDRP gzh a.
Proof.
  intros gzh a b E H. unfold HDRP in *.
  rewrite (hp_st _ _ E), (hp_wr _ _ E), (hp_gh _ _ E), (hp_gi _ _ E). exact H.
Qed.

Lemma hp_fp_wr : forall x, ds_wrap (flush_pending x) = ds_wrap x.
Proof. intros x. exact (hp_wr _ _ (hpk_flush_pending x)). Qed.
Lemma hp_fp_gh : forall x, ds_gzhead (flush_pending x) = ds_gzhead x.
Proof. intros x. exact (hp_gh _ _ (hpk_flush_pending x)). Qed.
Lemma hp_fp_pbs : forall x, ds_pending_buf_size (flush_pending x) = ds_pending_buf_size x.
Proof.
  intros x. assert (B : ds_pending_buf_size (bi_flush x) = ds_pending_buf_size x).
  { unfold bi_flush. destruct (ds_bi_valid x =? 16); [reflexivity |]. destruct (8 <=? ds_bi_valid x); reflexivity. }
  unfold flush_pending, tr_flush_bits. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact B.
Qed.

Lemma hp_hc_st : forall gzh x beg, ds_status (hcrc_update gzh x beg) = ds_status x.
Proof. intros. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.
Lemma hp_hc_wr : forall gzh x beg, ds_wrap (hcrc_update gzh x beg) = ds_wrap x.
Proof. intros. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.
Lemma hp_hc_gh : forall gzh x beg, ds_gzhead (hcrc_update gzh x beg) = ds_gzhead x.
Proof. intros. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.
Lemma hp_hc_gi : forall gzh x beg, ds_gzindex (hcrc_update gzh x beg) = ds_gzindex x.
Proof. intros. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.
Lemma hp_hc_p : forall gzh x beg, ds_pending (hcrc_update gzh x beg) = ds_pending x.
Proof. intros. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.
Lemma hp_hc_pbs : forall gzh x beg, ds_pending_buf_size (hcrc_update gzh x beg) = ds_pending_buf_size x.
Proof. intros. unfold hcrc_update, crc_pending. destruct (_ && _); reflexivity. Qed.

Lemma hp_h0_st : forall gzh x, ds_status (hcrc0 gzh x) = ds_status x.
Proof. intros. unfold hcrc0, crc_pending. destruct (negb _); reflexivity. Qed.
Lemma hp_h0_wr : forall gzh x, ds_wrap (hcrc0 gzh x) = ds_wrap x.
Proof. intros. unfold hcrc0, crc_pending. destruct (negb _); reflexivity. Qed.
Lemma hp_h0_gh : forall gzh x, ds_gzhead (hcrc0 gzh x) = ds_gzhead x.
Proof. intros. unfold hcrc0, crc_pending. destruct (negb _); reflexivity. Qed.
Lemma hp_h0_gi : forall gzh x, ds_gzindex (hcrc0 gzh x) = ds_gzindex x.
Proof. intros. unfold hcrc0, crc_pending. destruct (negb _); reflexivity. Qed.
Lemma hp_h0_p : forall gzh x, ds_pending (hcrc0 gzh x) = ds_pending x.
Proof. intros. unfold hcrc0, crc_pending. destruct (negb _); reflexivity. Qed.
Lemma hp_h0_pbs : forall gzh x, ds_pending_buf_size (hcrc0 gzh x) = ds_pending_buf_size x.
Proof. intros. unfold hcrc0, crc_pending. destruct (negb _); reflexivity. Qed.

Lemma hp_puts : forall l s, hpk (puts s l) = hpk s /\ ds_pending_buf_size (puts s l) = ds_pending_buf_size s
  /\ ds_pending (puts s l) = ds_pending s + zlength l.
Proof.
  induction l as [|c l IH]; intros s; cbn [puts].
  - split; [reflexivity |]. split; [reflexivity |]. unfold zlength. cbn [length]. lia.
  - destruct (IH (put_byte s c)) as (A & B & C). split; [rewrite A; reflexivity |]. split; [rewrite B; reflexivity |].
    rewrite C. unfold zlength. cbn [length]. change (ds_pending (put_byte s c)) with (ds_pending s + 1). lia.
Qed.
Lemma hp_puts_st : forall l s, ds_status (puts s l) = ds_status s.
Proof. intros l s. exact (hp_st _ _ (proj1 (hp_puts l s))). Qed.
Lemma hp_puts_wr : forall l s, ds_wrap (puts s l) = ds_wrap s.
Proof. intros l s. exact (hp_wr _ _ (proj1 (hp_puts l s))). Qed.
Lemma hp_puts_gh : forall l s, ds_gzhead (puts s l) = ds_gzhead s.
Proof. intros l s. exact (hp_gh _ _ (proj1 (hp_puts l s))). Qed.
Lemma hp_puts_gi : forall l s, ds_gzindex (puts s l) = ds_gzindex s.
Proof. intros l s. exact (hp_gi _ _ (proj1 (hp_puts l s))). Qed.
Lemma hp_puts_pbs : forall l s, ds_pending_buf_size (puts s l) = ds_pending_buf_size s.
Proof. intros l s. exact (proj1 (proj2 (hp_puts l s))). Qed.
Lemma hp_puts_p : forall l s, ds_pending (puts s l) = ds_pending s + zlength l.
Proof. intros l s. exact (proj2 (proj2 (hp_puts l s))). Qed.

(**        's projection lemmas (ZdDeqEarlyU, its projdb list) and the ones above *)
Create HintDb hpdb.
#[local] Hint Rewrite pj_pending_status pj_strm_status pj_bi_valid_status pj_status_status pj_gzindex_status pj_strstart_status pj_gzhead_status pj_wrap_status pj_lookahead_status pj_pending_buf_size_status pj_level_status pj_strategy_status pj_pending_gzindex pj_strm_gzindex pj_bi_valid_gzindex pj_status_gzindex pj_gzindex_gzindex pj_strstart_gzindex pj_gzhead_gzindex pj_wrap_gzindex pj_lookahead_gzindex pj_pending_buf_size_gzindex pj_level_gzindex pj_strategy_gzindex pj_pending_last_flush pj_strm_last_flush pj_bi_valid_last_flush pj_status_last_flush pj_gzindex_last_flush pj_strstart_last_flush pj_gzhead_last_flush pj_wrap_last_flush pj_lookahead_last_flush pj_pending_buf_size_last_flush pj_level_last_flush pj_strategy_last_flush pj_pending_pending pj_strm_pending pj_bi_valid_pending pj_status_pending pj_gzindex_pending pj_strstart_pending pj_gzhead_pending pj_wrap_pending pj_lookahead_pending pj_pending_buf_size_pending pj_level_pending pj_strategy_pending pj_pending_pending_buf pj_strm_pending_buf pj_bi_valid_pending_buf pj_status_pending_buf pj_gzindex_pending_buf pj_strstart_pending_buf pj_gzhead_pending_buf pj_wrap_pending_buf pj_lookahead_pending_buf pj_pending_buf_size_pending_buf pj_level_pending_buf pj_strategy_pending_buf pj_pending_strm pj_strm_strm pj_bi_valid_strm pj_status_strm pj_gzindex_strm pj_strstart_strm pj_gzhead_strm pj_wrap_strm pj_lookahead_strm pj_pending_buf_size_strm pj_level_strm pj_strategy_strm pj_pending_copy_extra pj_pending_crc_pending pj_strm_copy_extra pj_bi_valid_copy_extra pj_bi_valid_crc_pending pj_status_copy_extra pj_status_crc_pending pj_gzindex_copy_extra pj_gzindex_crc_pending pj_strstart_copy_extra pj_strstart_crc_pending pj_gzhead_copy_extra pj_gzhead_crc_pending pj_wrap_copy_extra pj_wrap_crc_pending pj_lookahead_copy_extra pj_lookahead_crc_pending pj_pending_buf_size_copy_extra pj_pending_buf_size_crc_pending pj_level_copy_extra pj_level_crc_pending pj_strategy_copy_extra pj_strategy_crc_pending pj_avail_out_cset_adler pj_avail_out_crc_pending pj_avail_in_cset_adler pj_avail_in_crc_pending pb_pending pb_strm pb_bi pb_status pb_gzindex pb_strstart pb_gzhead pb_wrap pb_look pb_size pb_level pb_strategy : hpdb.
#[local] Hint Rewrite status_flush_pending hp_fp_wr hp_fp_gh flush_pending_gzindex hp_fp_pbs
  hp_hc_st hp_hc_wr hp_hc_gh hp_hc_gi hp_hc_p hp_hc_pbs hp_h0_st hp_h0_wr hp_h0_gh hp_h0_gi hp_h0_p hp_h0_pbs
  hp_puts_st hp_puts_wr hp_puts_gh hp_puts_gi hp_puts_pbs hp_puts_p : hpdb.

Lemma hpk_slf : forall y v, hpk (set_last_flush y v) = hpk y. Proof. intros; reflexivity. Qed.
Lemma hpk_sss : forall y v, hpk (set_strstart y v) = hpk y. Proof. intros; reflexivity. Qed.
Lemma hpk_sbs : forall y v, hpk (set_block_start y v) = hpk y. Proof. intros; reflexivity. Qed.
Lemma hpk_sins : forall y v, hpk (set_insert y v) = hpk y. Proof. intros; reflexivity. Qed.
Create HintDb hkdb.
#[local] Hint Rewrite hpk_flush_pending hpk_tr_align hpk_tr_stored_block hpk_clear_hash hpk_slf hpk_sss hpk_sbs hpk_sins
  : hkdb.

(** split every [if] whose test is not yet a constructor *)
Local Ltac ifs := repeat (cbv beta iota; match goal with |- context [if ?b then _ else _] =>
  lazymatch b with true => fail | false => fail | _ => destruct b end end).

(** state codes are distinct *)
Local Ltac cst_in C := cbv in C; discriminate C.
Local Ltac cst := let C := fresh "C" in intros C; cst_in C.

(** rewrite every [ds_status x =? c] by its value under [HS : ds_status x = K] (       's st_rw) *)
Local Ltac st_rw x HS :=
  lazymatch type of HS with
  | ds_status x = ?K =>
      repeat match goal with
      | |- context [ds_status x =? ?c] =>
          let v := eval vm_compute in (K =? c) in
          let b := fresh "b" in
          assert (b : (ds_status x =? c) = v) by (rewrite HS; reflexivity);
          rewrite b; clear b
      end
  end.

(* ===================================================================== *)
(** ** HDRP by state *)
(* ===================================================================== *)

(** a status outside the five gzip header states *)
Definition nhdr (st : Z) : Prop :=
  st <> GZIP_STATE /\ st <> EXTRA_STATE /\ st <> NAME_STATE /\ st <> COMMENT_STATE /\ st <> HCRC_STATE.

Lemma nhdr_busy : nhdr BUSY_STATE.
Proof. unfold nhdr. repeat split; cst. Qed.
Lemma nhdr_fin : nhdr FINISH_STATE.
Proof. unfold nhdr. repeat split; cst. Qed.

Lemma HDRP_vac : forall gzh s, nhdr (ds_status s) -> HDRP gzh s.
Proof.
  intros gzh s (N1 & N2 & N3 & N4 & N5). unfold HDRP.
  split; [intros [E|[E|[E|[E|E]]]]; contradiction |].
  split; [intros [E|[E|[E|E]]]; contradiction |].
  split; [intros E; contradiction |]. split; intros E; contradiction.
Qed.

Lemma HDRP_at_extra : forall gzh x, ds_status x = EXTRA_STATE -> ds_wrap x = 2 -> ds_gzhead x <> 0 ->
  match gzh_extra gzh with
  | Some _ => 0 <= ds_gzindex x <= Z.land (gzh_extra_len gzh) 65535
  | None => ds_gzindex x = 0
  end -> HDRP gzh x.
Proof.
  intros gzh x S W G X. unfold HDRP. rewrite S.
  split; [intros _; exact W |]. split; [intros _; exact G |]. split; [intros _; exact X |].
  split; intros C; cst_in C.
Qed.
Lemma HDRP_at_name : forall gzh x, ds_status x = NAME_STATE -> ds_wrap x = 2 -> ds_gzhead x <> 0 ->
  hstr_ok (gzh_name gzh) (ds_gzindex x) -> HDRP gzh x.
Proof.
  intros gzh x S W G X. unfold HDRP. rewrite S.
  split; [intros _; exact W |]. split; [intros _; exact G |]. split; [intros C; cst_in C |].
  split; [intros _; exact X | intros C; cst_in C].
Qed.
Lemma HDRP_at_comment : forall gzh x, ds_status x = COMMENT_STATE -> ds_wrap x = 2 -> ds_gzhead x <> 0 ->
  hstr_ok (gzh_comment gzh) (ds_gzindex x) -> HDRP gzh x.
Proof.
  intros gzh x S W G X. unfold HDRP. rewrite S.
  split; [intros _; exact W |]. split; [intros _; exact G |]. split; [intros C; cst_in C |].
  split; [intros C; cst_in C | intros _; exact X].
Qed.
Lemma HDRP_at_hcrc : forall gzh x, ds_status x = HCRC_STATE -> ds_wrap x = 2 -> ds_gzhead x <> 0 -> HDRP gzh x.
Proof.
  intros gzh x S W G. unfold HDRP. rewrite S.
  split; [intros _; exact W |]. split; [intros _; exact G |]. split; [intros C; cst_in C |].
  split; intros C; cst_in C.
Qed.

(** HDRP gives        's gzp (ZdDeqEarlyU: the guard's premise) *)
Lemma HDRP_gzp : forall gzh s, HDRP gzh s -> gzp gzh s.
Proof.
  intros gzh s (HA & HB & HC & HD & HE). unfold gzp. unfold hstr_ok in HD, HE.
  split; [| split; [| split]].
  - intros [E|[E|E]].
    + specialize (HC E). revert HC. destruct (gzh_extra gzh); lia.
    + specialize (HD E). revert HD. destruct (gzh_name gzh); lia.
    + specialize (HE E). revert HE. destruct (gzh_comment gzh); lia.
  - intros E N. specialize (HC E). revert HC N. destruct (gzh_extra gzh) as [x|]; [intros h _; lia |].
    intros _ N. exfalso. exact (N eq_refl).
  - intros E N. specialize (HC E). revert HC. rewrite N. exact (fun h => h).
  - intros E N. specialize (HD E). revert HD. rewrite N. exact (fun h => h).
Qed.

(* ===================================================================== *)
(** ** The header strings *)
(* ===================================================================== *)

Lemma hstr_ok0 : forall o, hstr_ok o 0.
Proof. intros [l|]; cbn [hstr_ok]; lia. Qed.

(** the byte at the NUL-free prefix's end is 0 (the NUL, or past the end) *)
Lemma hstr_nth : forall l, nth (hstrlen l) l 0 = 0.
Proof.
  induction l as [|c r IH]; [reflexivity |]. cbn [hstrlen].
  destruct (Z.eqb_spec c 0) as [E|E]; cbn [nth]; [exact E | exact IH].
Qed.

Lemma hstr_lt : forall str i, 0 <= i <= Z.of_nat (hstrlen str) -> buf_get str i <> 0 -> i < Z.of_nat (hstrlen str).
Proof.
  intros str i R V. destruct (Z.eq_dec i (Z.of_nat (hstrlen str))) as [E|E]; [| lia].
  exfalso. apply V. unfold buf_get. rewrite E, Nat2Z.id. apply hstr_nth.
Qed.

(* ===================================================================== *)
(** ** The two loops *)
(* ===================================================================== *)

Lemma hp_xtrip : forall gzh s beg c,
  ds_status (xtrip gzh s beg c) = ds_status s /\ ds_wrap (xtrip gzh s beg c) = ds_wrap s
  /\ ds_gzhead (xtrip gzh s beg c) = ds_gzhead s /\ ds_gzindex (xtrip gzh s beg c) = ds_gzindex s + c
  /\ ds_pending_buf_size (xtrip gzh s beg c) = ds_pending_buf_size s.
Proof. intros gzh s beg c. unfold xtrip. cbv zeta. autorewrite with hpdb. repeat split; reflexivity. Qed.

(** EXTRA_STATE's copy loop: a trip that goes on copies [pending_buf_size - pending < left] bytes and leaves an empty
    buffer, so gzindex + left is kept; a return from inside leaves gzindex below the start's gzindex + left *)
Lemma extra_loop_hp : forall f gzh s beg lft,
  0 <= ds_pending s <= ds_pending_buf_size s -> ds_pending_buf_size s < 2 ^ 32 -> 0 <= lft < 2 ^ 32 ->
  0 <= ds_gzindex s ->
  match extra_loop f gzh s beg lft with
  | inl (t, _, _) => ds_status t = ds_status s /\ ds_wrap t = ds_wrap s /\ ds_gzhead t = ds_gzhead s
  | inr t => ds_status t = ds_status s /\ ds_wrap t = ds_wrap s /\ ds_gzhead t = ds_gzhead s
             /\ 0 <= ds_gzindex t <= ds_gzindex s + lft
  end.
Proof.
  induction f as [|f IH]; intros gzh s beg lft P B L G.
  - cbn [extra_loop]. repeat split; reflexivity.
  - rewrite DeflateDeqGz.extra_loop_S.   (*        's (xtrip); ZdDeqEarlyU's own extra_loop_S shadows it *)
    destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + lft)) as [Lt | Ge]; cbv beta iota.
    2: { repeat split; reflexivity. }
    rewrite (wrap32_id (ds_pending_buf_size s - ds_pending s)) by lia.
    remember (ds_pending_buf_size s - ds_pending s) as c eqn:Hc.
    destruct (hp_xtrip gzh s beg c) as (Xst & Xwr & Xgh & Xgi & Xpbs).
    set (t := xtrip gzh s beg c) in *. clearbody t.
    destruct (Z.eqb_spec (ds_pending t) 0) as [P0 | P0]; cbn [negb].
    + rewrite (wrap32_id (lft - c)) by lia.
      specialize (IH gzh t 0 (lft - c) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (extra_loop f gzh t 0 (lft - c)) as [[[u b1] l1] | u].
      * destruct IH as (U1 & U2 & U3). repeat split; congruence.
      * destruct IH as (U1 & U2 & U3 & U4). repeat split; [congruence | congruence | congruence | lia | lia].
    + autorewrite with hpdb. repeat split; [congruence | congruence | congruence | lia | lia].
Qed.

Lemma hp_str_pre : forall gzh s beg, hpk (fst (fst (str_pre gzh s beg))) = hpk s.
Proof.
  intros gzh s beg. unfold str_pre.
  destruct (ds_pending s =? ds_pending_buf_size s); [| reflexivity].
  destruct (negb _); cbn [fst]; unfold hpk; autorewrite with hpdb; reflexivity.
Qed.

(** NAME_STATE / COMMENT_STATE's loop: it reads [str] at gzindex and steps past a byte only when it is not 0, so
    gzindex stays at most the NUL-free prefix *)
Lemma str_loop_hp : forall f gzh str s beg, 0 <= ds_gzindex s <= Z.of_nat (hstrlen str) ->
  match str_loop f gzh str s beg with
  | inl (t, _) => ds_status t = ds_status s /\ ds_wrap t = ds_wrap s /\ ds_gzhead t = ds_gzhead s
  | inr t => ds_status t = ds_status s /\ ds_wrap t = ds_wrap s /\ ds_gzhead t = ds_gzhead s
             /\ 0 <= ds_gzindex t <= Z.of_nat (hstrlen str)
  end.
Proof.
  induction f as [|f IH]; intros gzh str s beg G.
  - cbn [str_loop]. repeat split; reflexivity.
  - rewrite DeflateDeqGz.str_loop_S.   (*        's (str_pre); ZdDeqEarlyU's own str_loop_S shadows it *)
    pose proof (hp_str_pre gzh s beg) as P.
    destruct (str_pre gzh s beg) as [[a b] c]. cbn [fst] in P. cbv beta iota.
    pose proof (hp_st _ _ P) as Pst. pose proof (hp_wr _ _ P) as Pwr.
    pose proof (hp_gh _ _ P) as Pgh. pose proof (hp_gi _ _ P) as Pgi.
    destruct c; cbv beta iota.
    + repeat split; [exact Pst | exact Pwr | exact Pgh | lia | lia].
    + destruct (Z.eqb_spec (buf_get str (ds_gzindex a)) 0) as [V | V]; cbv beta iota.
      * autorewrite with hpdb. repeat split; assumption.
      * assert (Lt : ds_gzindex a < Z.of_nat (hstrlen str)) by (apply hstr_lt; [lia | exact V]).
        specialize (IH gzh str (put_byte (set_gzindex a (ds_gzindex a + 1)) (buf_get str (ds_gzindex a))) b).
        autorewrite with hpdb in IH. specialize (IH ltac:(lia)).
        destruct (str_loop f gzh str (put_byte (set_gzindex a (ds_gzindex a + 1)) (buf_get str (ds_gzindex a))) b)
          as [[u e] | u].
        -- destruct IH as (U1 & U2 & U3). repeat split; congruence.
        -- destruct IH as (U1 & U2 & U3 & U4). repeat split; [congruence | congruence | congruence | lia | lia].
Qed.

(* ===================================================================== *)
(** ** The header states *)
(* ===================================================================== *)

(** one header step that hands its own status [sg] to [nx] when it goes on, and passes any other status through *)
Definition HSTEP (gzh : gz_header) (sg nx : Z) (s : deflate_state) (r : deflate_state * option Z) : Prop :=
  HDRP gzh (fst r)
  /\ (snd r = None -> (ds_status s = sg -> ds_status (fst r) = nx) /\ (ds_status s <> sg -> fst r = s)).

(** a chain of steps from the statuses [S] on: a pass that goes on leaves BUSY_STATE, or passes another status *)
Definition HPOST (gzh : gz_header) (S : Z -> Prop) (s : deflate_state) (r : deflate_state * option Z) : Prop :=
  HDRP gzh (fst r)
  /\ (snd r = None -> (S (ds_status s) -> ds_status (fst r) = BUSY_STATE) /\ (~ S (ds_status s) -> fst r = s)).

Lemma bindS : forall gzh sg nx (S : Z -> Prop) s (X : deflate_state * option Z)
                (K : deflate_state -> deflate_state * option Z),
  S nx -> HSTEP gzh sg nx s X -> (forall t, HDRP gzh t -> HPOST gzh S t (K t)) ->
  HPOST gzh (fun st => st = sg \/ S st) s
    (let '(t, r) := X in match r with Some rc => (t, Some rc) | None => K t end).
Proof.
  intros gzh sg nx S s X K Snx [X1 X2] KS. unfold HPOST.
  destruct X as [t [rc|]]; cbn [fst snd] in X1, X2 |- *.
  - split; [exact X1 | intros E; discriminate E].
  - destruct (X2 eq_refl) as [X3 X4]. destruct (KS t X1) as [K1 K2]. split; [exact K1 |].
    intros N. destruct (K2 N) as [K3 K4]. split.
    + intros [E|E].
      * apply K3. rewrite (X3 E). exact Snx.
      * destruct (Z.eq_dec (ds_status s) sg) as [E'|E'].
        -- apply K3. rewrite (X3 E'). exact Snx.
        -- pose proof (X4 E') as Ts. subst t. apply K3. exact E.
    + intros NS. assert (Ns : ds_status s <> sg) by (intros E; apply NS; left; exact E).
      pose proof (X4 Ns) as Ts. subst t. apply K4. intros E; apply NS; right; exact E.
Qed.

Lemma ph2_busy : forall t, ds_status (fst (hcrc_ph2 t)) = BUSY_STATE.
Proof. intros t. unfold hcrc_ph2, need_room. destruct (negb _); cbn [fst]; autorewrite with hpdb; reflexivity. Qed.

Lemma hp_room : forall s, hpk (fst (hcrc_room s)) = hpk s.
Proof.
  intros s. unfold hcrc_room, need_room.
  destruct (_ <? _); [| reflexivity]. destruct (negb _); cbn [fst]; unfold hpk; autorewrite with hpdb; reflexivity.
Qed.

Lemma hc_stage : forall gzh s, HDRP gzh s -> HPOST gzh (fun st => st = HCRC_STATE) s (deflate_hcrc_state gzh s).
Proof.
  intros gzh s H. unfold HPOST.
  destruct (Z.eq_dec (ds_status s) HCRC_STATE) as [E|E].
  2: { rewrite (hcrc_state_other gzh s E). cbn [fst snd]. split; [exact H |].
       intros _. split; [intros E'; exfalso; exact (E E') | reflexivity]. }
  rewrite (hcrc_state_eq gzh s E). unfold hcrc_ph1.
  destruct (negb (gzh_hcrc gzh =? 0)).
  - pose proof (hp_room s) as R. destruct (hcrc_room s) as [a [rc|]]; cbn [fst snd] in R |- *.
    + split; [exact (HDRP_hpk gzh a s R H) | intros C; discriminate C].
    + pose proof (ph2_busy (hcrc_put a)) as B. destruct (hcrc_ph2 (hcrc_put a)) as [b r]; cbn [fst snd] in B |- *.
      split; [apply HDRP_vac; rewrite B; exact nhdr_busy |].
      intros _. split; [intros _; exact B | intros C; exfalso; exact (C E)].
  - pose proof (ph2_busy s) as B. destruct (hcrc_ph2 s) as [b r]; cbn [fst snd] in B |- *.
    split; [apply HDRP_vac; rewrite B; exact nhdr_busy |].
    intros _. split; [intros _; exact B | intros C; exfalso; exact (C E)].
Qed.

Lemma cm_stage : forall gzh s, HDRP gzh s -> HSTEP gzh COMMENT_STATE HCRC_STATE s (deflate_comment_state gzh s).
Proof.
  intros gzh s H. unfold HSTEP.
  destruct (Z.eq_dec (ds_status s) COMMENT_STATE) as [E|E].
  2: { rewrite (comment_other gzh s E). cbn [fst snd]. split; [exact H |].
       intros _. split; [intros E'; exfalso; exact (E E') | reflexivity]. }
  pose proof H as (HA & HB & _ & _ & HE).
  assert (W : ds_wrap s = 2) by (apply HA; right; right; right; left; exact E).
  assert (G : ds_gzhead s <> 0) by (apply HB; right; right; left; exact E).
  specialize (HE E).
  unfold deflate_comment_state. rewrite (proj2 (Z.eqb_eq _ _) E). cbn [negb].
  revert HE. destruct (gzh_comment gzh) as [cm|] eqn:EC; intros HE.
  - cbn [gz_str hstr_ok] in HE |- *.
    pose proof (str_loop_hp (S (length cm)) gzh cm s (ds_pending s) HE) as SL.
    destruct (str_loop (S (length cm)) gzh cm s (ds_pending s)) as [[t b] | t]; cbn [fst snd].
    + destruct SL as (T1 & T2 & T3). split.
      * apply HDRP_at_hcrc; autorewrite with hpdb; [reflexivity | congruence | rewrite T3; exact G].
      * intros _. split; [intros _; autorewrite with hpdb; reflexivity | intros C; exfalso; exact (C E)].
    + destruct SL as (T1 & T2 & T3 & T4). split.
      * apply HDRP_at_comment; [congruence | congruence | rewrite T3; exact G | rewrite EC; cbn [hstr_ok]; exact T4].
      * intros C; discriminate C.
  - cbn [fst snd]. split.
    + apply HDRP_at_hcrc; autorewrite with hpdb; [reflexivity | exact W | exact G].
    + intros _. split; [intros _; autorewrite with hpdb; reflexivity | intros C; exfalso; exact (C E)].
Qed.

Lemma nm_stage : forall gzh s, HDRP gzh s -> HSTEP gzh NAME_STATE COMMENT_STATE s (deflate_name_state gzh s).
Proof.
  intros gzh s H. unfold HSTEP.
  destruct (Z.eq_dec (ds_status s) NAME_STATE) as [E|E].
  2: { rewrite (name_other gzh s E). cbn [fst snd]. split; [exact H |].
       intros _. split; [intros E'; exfalso; exact (E E') | reflexivity]. }
  pose proof H as (HA & HB & _ & HD & _).
  assert (W : ds_wrap s = 2) by (apply HA; right; right; left; exact E).
  assert (G : ds_gzhead s <> 0) by (apply HB; right; left; exact E).
  specialize (HD E).
  unfold deflate_name_state. rewrite (proj2 (Z.eqb_eq _ _) E). cbn [negb].
  revert HD. destruct (gzh_name gzh) as [nm|] eqn:EN; intros HD.
  - cbn [gz_str hstr_ok] in HD |- *.
    pose proof (str_loop_hp (S (length nm)) gzh nm s (ds_pending s) HD) as SL.
    destruct (str_loop (S (length nm)) gzh nm s (ds_pending s)) as [[t b] | t]; cbn [fst snd].
    + destruct SL as (T1 & T2 & T3). split.
      * apply HDRP_at_comment; autorewrite with hpdb; [reflexivity | congruence | rewrite T3; exact G | apply hstr_ok0].
      * intros _. split; [intros _; autorewrite with hpdb; reflexivity | intros C; exfalso; exact (C E)].
    + destruct SL as (T1 & T2 & T3 & T4). split.
      * apply HDRP_at_name; [congruence | congruence | rewrite T3; exact G | rewrite EN; cbn [hstr_ok]; exact T4].
      * intros C; discriminate C.
  - cbn [hstr_ok] in HD. cbn [fst snd]. split.
    + apply HDRP_at_comment; autorewrite with hpdb; [reflexivity | exact W | exact G | rewrite HD; apply hstr_ok0].
    + intros _. split; [intros _; autorewrite with hpdb; reflexivity | intros C; exfalso; exact (C E)].
Qed.

(** the facts EXTRA_STATE's loop needs: the pending bytes inside a buffer below 2^32 *)
Definition PRx (s : deflate_state) : Prop :=
  0 <= ds_pending s <= ds_pending_buf_size s /\ ds_pending_buf_size s < 2 ^ 32.

Lemma ex_stage : forall gzh s, HDRP gzh s -> (ds_status s = EXTRA_STATE -> PRx s) ->
  HSTEP gzh EXTRA_STATE NAME_STATE s (deflate_extra_state gzh s).
Proof.
  intros gzh s H PR. unfold HSTEP.
  destruct (Z.eq_dec (ds_status s) EXTRA_STATE) as [E|E].
  2: { rewrite (extra_other gzh s E). cbn [fst snd]. split; [exact H |].
       intros _. split; [intros E'; exfalso; exact (E E') | reflexivity]. }
  destruct (PR E) as (P0 & P1).
  pose proof H as (HA & HB & HC & _ & _).
  assert (W : ds_wrap s = 2) by (apply HA; right; left; exact E).
  assert (G : ds_gzhead s <> 0) by (apply HB; left; exact E).
  specialize (HC E).
  unfold deflate_extra_state. rewrite (proj2 (Z.eqb_eq _ _) E). cbn [negb].
  revert HC. destruct (gzh_extra gzh) as [ex|] eqn:EX; intros HC.
  - pose proof (land16 (gzh_extra_len gzh)) as L16.
    rewrite (wrap32_id (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)) by lia.
    pose proof (extra_loop_hp (S (S (Z.to_nat (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)))) gzh s (ds_pending s)
                  (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as XL.
    destruct (extra_loop (S (S (Z.to_nat (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)))) gzh s (ds_pending s)
                (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)) as [[[t b] l] | t]; cbv zeta; cbn [fst snd].
    + destruct XL as (T1 & T2 & T3). split.
      * apply HDRP_at_name; autorewrite with hpdb; [reflexivity | congruence | rewrite T3; exact G | apply hstr_ok0].
      * intros _. split; [intros _; autorewrite with hpdb; reflexivity | intros C; exfalso; exact (C E)].
    + destruct XL as (T1 & T2 & T3 & T4). split.
      * apply HDRP_at_extra; [congruence | congruence | rewrite T3; exact G | rewrite EX; lia].
      * intros C; discriminate C.
  - cbn [fst snd]. split.
    + apply HDRP_at_name; autorewrite with hpdb; [reflexivity | exact W | exact G | rewrite HC; apply hstr_ok0].
    + intros _. split; [intros _; autorewrite with hpdb; reflexivity | intros C; exfalso; exact (C E)].
Qed.

Lemma fc_hdrp : forall gzh s, HDRP gzh s ->
  HPOST gzh (fun st => st = COMMENT_STATE \/ st = HCRC_STATE) s (from_comment gzh s).
Proof.
  intros gzh s H. unfold from_comment.
  apply (bindS gzh COMMENT_STATE HCRC_STATE (fun st => st = HCRC_STATE) s (deflate_comment_state gzh s)
           (deflate_hcrc_state gzh)).
  - reflexivity.
  - apply cm_stage. exact H.
  - intros t Ht. apply hc_stage. exact Ht.
Qed.

Lemma fn_hdrp : forall gzh s, HDRP gzh s ->
  HPOST gzh (fun st => st = NAME_STATE \/ (st = COMMENT_STATE \/ st = HCRC_STATE)) s (from_name gzh s).
Proof.
  intros gzh s H. unfold from_name.
  apply (bindS gzh NAME_STATE COMMENT_STATE (fun st => st = COMMENT_STATE \/ st = HCRC_STATE) s
           (deflate_name_state gzh s) (from_comment gzh)).
  - cbv beta. left. reflexivity.
  - apply nm_stage. exact H.
  - intros t Ht. apply fc_hdrp. exact Ht.
Qed.

Lemma fx_hdrp : forall gzh s, HDRP gzh s -> (ds_status s = EXTRA_STATE -> PRx s) ->
  HPOST gzh (fun st => st = EXTRA_STATE \/ (st = NAME_STATE \/ (st = COMMENT_STATE \/ st = HCRC_STATE))) s
    (from_extra gzh s).
Proof.
  intros gzh s H P. unfold from_extra.
  apply (bindS gzh EXTRA_STATE NAME_STATE (fun st => st = NAME_STATE \/ (st = COMMENT_STATE \/ st = HCRC_STATE)) s
           (deflate_extra_state gzh s) (from_name gzh)).
  - cbv beta. left. reflexivity.
  - apply ex_stage; assumption.
  - intros t Ht. apply fn_hdrp. exact Ht.
Qed.

(** the facts deflate_core_g gives the header states: an empty buffer (the pending flush drained it, or nothing was
    pending), room for the 12-byte gzip header, sizes below 2^32 *)
Definition F3IN (s : deflate_state) : Prop := ds_pending s = 0 /\ 12 <= ds_pending_buf_size s < 2 ^ 32.

Lemma PRx_F3IN : forall s, F3IN s -> PRx s.
Proof. intros s (P & B1 & B2). unfold PRx. lia. Qed.

(** GZIP_STATE: without a record, BUSY_STATE; with one, EXTRA_STATE at gzindex 0 with at most 12 bytes pending *)
Lemma gz_stage : forall gzh s, HDRP gzh s -> ds_status s = GZIP_STATE -> F3IN s ->
  match deflate_gzip_header_g gzh s with
  | (a, Some _) => ds_status a = BUSY_STATE
  | (a, None) => ds_status a = BUSY_STATE \/ (ds_status a = EXTRA_STATE /\ HDRP gzh a /\ PRx a)
  end.
Proof.
  intros gzh s H G (P0 & B1 & B2).
  destruct (Z.eq_dec (ds_gzhead s) 0) as [Z0 | Z0].
  - rewrite (deflate_gzip_header_g_null gzh s Z0). pose proof (deflate_gzip_header_facts s) as [_ S].
    destruct (deflate_gzip_header s) as [a [rc|]]; cbn [fst] in S; [exact S | left; exact S].
  - rewrite (gzip_header_g_eq gzh s Z0). right.
    pose proof H as (HA & _).
    assert (W : ds_wrap s = 2) by (apply HA; left; exact G).
    pose proof (zlength_gzg_bytes gzh s) as L12.
    assert (L0 : 0 <= zlength (gzg_bytes gzh s)) by (unfold zlength; lia).
    split; [autorewrite with hpdb; reflexivity |]. split.
    + apply HDRP_at_extra; autorewrite with hpdb; [reflexivity | exact W | exact Z0 |].
      destruct (gzh_extra gzh); [pose proof (land16 (gzh_extra_len gzh)); lia | reflexivity].
    + unfold PRx. autorewrite with hpdb. lia.
Qed.

Definition IN4 (st : Z) : Prop := st = EXTRA_STATE \/ st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE.

Lemma in4_dec : forall st, IN4 st \/ ~ IN4 st.
Proof.
  intros st. unfold IN4.
  destruct (Z.eq_dec st EXTRA_STATE) as [E1|E1]; [left; left; exact E1 |].
  destruct (Z.eq_dec st NAME_STATE) as [E2|E2]; [left; right; left; exact E2 |].
  destruct (Z.eq_dec st COMMENT_STATE) as [E3|E3]; [left; right; right; left; exact E3 |].
  destruct (Z.eq_dec st HCRC_STATE) as [E4|E4]; [left; right; right; right; exact E4 |].
  right. intros [X|[X|[X|X]]]; contradiction.
Qed.

(** the header pass of one call (       's f3g_spec): HDRP after it, and a pass that goes on leaves no header state *)
Lemma f3g_hdrp : forall gzh s, HDRP gzh s -> F3IN s ->
  HDRP gzh (fst (f3g_spec gzh s)) /\ (snd (f3g_spec gzh s) = None -> nhdr (ds_status (fst (f3g_spec gzh s)))).
Proof.
  intros gzh s H F. unfold f3g_spec. cbv zeta.
  destruct ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) eqn:IW; cbv beta iota.
  - assert (SB : ds_status (set_status s BUSY_STATE) = BUSY_STATE) by reflexivity.
    st_rw (set_status s BUSY_STATE) SB. cbv beta iota.
    rewrite (from_extra_busy gzh _ SB). cbn [fst snd].
    split; [apply HDRP_vac; rewrite SB; exact nhdr_busy | intros _; rewrite SB; exact nhdr_busy].
  - destruct (Z.eqb_spec (ds_status s) INIT_STATE) as [I|I]; cbv beta iota.
    + pose proof (deflate_zlib_header_facts s) as [_ ZS].
      destruct (deflate_zlib_header s) as [a [rc|]]; cbn [fst snd] in ZS |- *.
      * split; [apply HDRP_vac; rewrite ZS; exact nhdr_busy | intros C; discriminate C].
      * st_rw a ZS. cbv beta iota. rewrite (from_extra_busy gzh a ZS). cbn [fst snd].
        split; [apply HDRP_vac; rewrite ZS; exact nhdr_busy | intros _; rewrite ZS; exact nhdr_busy].
    + destruct (Z.eqb_spec (ds_status s) GZIP_STATE) as [G|G]; cbv beta iota.
      * pose proof (gz_stage gzh s H G F) as GS.
        destruct (deflate_gzip_header_g gzh s) as [a [rc|]]; cbn [fst snd].
        -- split; [apply HDRP_vac; rewrite GS; exact nhdr_busy | intros C; discriminate C].
        -- destruct GS as [GB | (GE & GH & GP)].
           ++ rewrite (from_extra_busy gzh a GB). cbn [fst snd].
              split; [apply HDRP_vac; rewrite GB; exact nhdr_busy | intros _; rewrite GB; exact nhdr_busy].
           ++ destruct (fx_hdrp gzh a GH (fun _ => GP)) as [X1 X2]. split; [exact X1 |].
              intros N. destruct (X2 N) as [X3 _]. rewrite X3; [exact nhdr_busy | left; exact GE].
      * destruct (fx_hdrp gzh s H (fun _ => PRx_F3IN s F)) as [X1 X2]. split; [exact X1 |].
        intros N. destruct (X2 N) as [X3 X4].
        destruct (in4_dec (ds_status s)) as [D|D].
        -- rewrite X3; [exact nhdr_busy | exact D].
        -- rewrite X4 by exact D. unfold IN4 in D. unfold nhdr.
           split; [exact G |]. split; [intros X; apply D; left; exact X |].
           split; [intros X; apply D; right; left; exact X |].
           split; [intros X; apply D; right; right; left; exact X | intros X; apply D; right; right; right; exact X].
Qed.

(* ===================================================================== *)
(** ** One deflate() call *)
(* ===================================================================== *)

(** the counter ranges at the call's entry (each a field of        's LF, ZdDeqDeflateU) *)
Definition HIN (s : deflate_state) : Prop :=
  0 <= ds_bi_valid s <= 16 /\ 0 <= ds_pending s /\ ds_pending s + 2 < 2 ^ 32 /\ 0 <= cs_avail_out (ds_strm s)
  /\ 12 <= ds_pending_buf_size s < 2 ^ 32.

(** the checks and the pending flush: the header key is kept, a FINISH_STATE stream stays one, and the header states
    get an empty buffer *)
Lemma f2_facts : forall s flush, HIN s ->
  match f2_spec s flush with
  | F2Ret a _ => hpk a = hpk s
  | F2Hdr a => hpk a = hpk s /\ F3IN a
  | F2Fin a => hpk a = hpk s /\ ds_status a = FINISH_STATE
  end.
Proof.
  intros s flush (Hb & Hp & Hw & Ho & Hz).
  assert (TAIL : forall x, hpk x = hpk s -> F3IN x ->
    match (if (ds_status x =? FINISH_STATE) && negb (cs_avail_in (ds_strm x) =? 0)
           then let '(s0, rc) := err_return x Z_BUF_ERROR in F2Ret s0 rc
           else if ds_status x =? FINISH_STATE then F2Fin x else F2Hdr x) with
    | F2Ret a _ => hpk a = hpk s
    | F2Hdr a => hpk a = hpk s /\ F3IN a
    | F2Fin a => hpk a = hpk s /\ ds_status a = FINISH_STATE
    end).
  { intros x K F. destruct ((ds_status x =? FINISH_STATE) && negb (cs_avail_in (ds_strm x) =? 0)); cbv beta iota.
    - pose proof (hpk_err_return x Z_BUF_ERROR) as E. destruct (err_return x Z_BUF_ERROR) as [e r].
      cbn [fst] in E. cbv beta iota. congruence.
    - destruct (Z.eqb_spec (ds_status x) FINISH_STATE) as [FS|FS]; cbv beta iota; split; assumption. }
  unfold f2_spec. cbv zeta.
  destruct (Z.eqb_spec (ds_pending (set_last_flush s flush)) 0) as [P0 | P0]; cbn [negb]; cbv beta iota.
  - match goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota.
    + pose proof (hpk_err_return (set_last_flush s flush) Z_BUF_ERROR) as E.
      destruct (err_return (set_last_flush s flush) Z_BUF_ERROR) as [e r]. cbn [fst] in E. cbv beta iota. exact E.
    + apply TAIL; [reflexivity |]. split; [exact P0 |]. autorewrite with hpdb. lia.
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush)))) 0) as [A0 | A0];
      cbv beta iota.
    + unfold hpk. autorewrite with hpdb. reflexivity.
    + apply TAIL; [unfold hpk; autorewrite with hpdb; reflexivity |].
      pose proof (flush_pending_counts (set_last_flush s flush)) as FC. autorewrite with hpdb in FC.
      specialize (FC Hb Hp Ho ltac:(lia)). cbv zeta in FC. destruct FC as (F1 & F2 & _).
      split; [lia | autorewrite with hpdb; lia].
Qed.

Definition front_ok (gzh : gz_header) (o : front_out) : Prop :=
  match o with FrontRet t _ => HDRP gzh t | FrontBlocks t => nhdr (ds_status t) | FrontIdle t => nhdr (ds_status t) end.

Lemma boi_ok : forall gzh t flush, nhdr (ds_status t) -> front_ok gzh (blocks_or_idle t flush).
Proof.
  intros gzh t flush N. unfold blocks_or_idle.
  destruct (blocks_cond t flush); [exact N |]. destruct (flush =? Z_NO_FLUSH); [apply HDRP_vac; exact N | exact N].
Qed.

(**        's front_spec_g: a return keeps HDRP; the blocks / idle tail starts outside the header states *)
Lemma front_hdrp : forall gzh s flush, HDRP gzh s -> HIN s -> front_ok gzh (front_spec_g gzh s flush).
Proof.
  intros gzh s flush H HI. unfold front_spec_g.
  destruct (f1_spec s flush) as [[a c]|] eqn:F1.
  - cbn [front_ok]. revert F1. unfold f1_spec, err_return. ifs; intros F1; try discriminate F1;
      injection F1 as <- <-; first [exact H | apply (HDRP_hpk gzh _ s); [reflexivity | exact H]].
  - pose proof (f2_facts s flush HI) as F2.
    destruct (f2_spec s flush) as [a c | a | a]; cbn [front_ok].
    + exact (HDRP_hpk gzh a s F2 H).
    + destruct F2 as [K F3]. pose proof (f3g_hdrp gzh a (HDRP_hpk gzh a s K H) F3) as [Y1 Y2].
      destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst snd front_ok] in Y1, Y2 |- *.
      * exact Y1.
      * apply boi_ok. exact (Y2 eq_refl).
    + destruct F2 as [K FS]. apply boi_ok. rewrite FS. exact nhdr_fin.
Qed.

(** the compressor and what follows it keep the header key, or set FINISH_STATE *)
Lemma blocks_body_st : forall t flush, nhdr (ds_status t) -> nhdr (ds_status (fst (blocks_body t flush))).
Proof.
  intros t flush N. unfold blocks_body.
  pose proof (hpk_run_compress_func t flush) as HA.
  destruct (run_compress_func t flush) as [a bs]. cbn [fst] in HA. cbv beta iota zeta.
  match goal with |- context [if ?b then set_status a FINISH_STATE else a] =>
    assert (NX : nhdr (ds_status (if b then set_status a FINISH_STATE else a)))
      by (destruct b; [exact nhdr_fin | rewrite (hp_st _ _ HA); exact N]);
    set (x := if b then set_status a FINISH_STATE else a) in *
  end.
  assert (K : forall y, hpk y = hpk x -> nhdr (ds_status y)) by (intros y Hy; rewrite (hp_st _ _ Hy); exact NX).
  clearbody x. apply K. ifs; cbn [fst]; autorewrite with hkdb; reflexivity.
Qed.

Lemma st_trailer : forall s, ds_status (fst (deflate_trailer s)) = ds_status s.
Proof.
  intros s. unfold deflate_trailer. cbv zeta.
  match goal with |- context [flush_pending ?Y] => set (x := flush_pending Y); assert (E : ds_status x = ds_status s) end.
  { subst x. rewrite status_flush_pending.
    destruct (ds_wrap s =? 2); [rewrite !status_put_byte | unfold putShortMSB; rewrite !status_put_byte]; reflexivity. }
  clearbody x. cbn [fst]. destruct (0 <? ds_wrap x); exact E.
Qed.

Lemma tail_nhdr : forall t flush, nhdr (ds_status t) -> nhdr (ds_status (fst (core_tail t flush))).
Proof.
  intros t flush N. unfold core_tail.
  destruct (negb (flush =? Z_FINISH)); [exact N |]. destruct (ds_wrap t <=? 0); [exact N |].
  rewrite st_trailer. exact N.
Qed.

(** E15 M2: deflate() with the header record keeps HDRP *)
Theorem HDRP_deflate_core_g : forall gzh s flush, HDRP gzh s -> HIN s -> HDRP gzh (fst (deflate_core_g gzh s flush)).
Proof.
  intros gzh s flush H HI. rewrite deflate_core_g_front.
  pose proof (front_hdrp gzh s flush H HI) as FP.
  destruct (front_spec_g gzh s flush) as [t rc | t | t]; cbn [front_ok fst] in FP |- *.
  - exact FP.
  - pose proof (blocks_body_st t flush FP) as B. destruct (blocks_body t flush) as [t2 [rc|]]; cbn [fst] in B |- *.
    + apply HDRP_vac. exact B.
    + apply HDRP_vac. apply tail_nhdr. exact B.
  - apply HDRP_vac. apply tail_nhdr. exact FP.
Qed.

Corollary HDRP_deflate_gm : forall gzh s zc flush, HDRP gzh s -> HIN (set_strm s (cstrm_of_call zc)) ->
  HDRP gzh (fst (deflate_gm gzh s zc flush)).
Proof.
  intros gzh s zc flush H HI. unfold deflate_gm. cbv zeta.
  pose proof (HDRP_deflate_core_g gzh (set_strm s (cstrm_of_call zc)) flush (HDRP_hpk gzh _ s eq_refl H) HI) as D.
  destruct (deflate_core_g gzh (set_strm s (cstrm_of_call zc)) flush) as [t rc]. exact D.
Qed.

(* ===================================================================== *)
(** ** deflateParams() *)
(* ===================================================================== *)

Lemma hp_params_switch : forall s level strategy, hpk (deflateParams_switch s level strategy) = hpk s.
Proof.
  intros s level strategy. unfold deflateParams_switch. cbv zeta.
  destruct (negb (ds_level s =? level)); cbv beta iota; [| reflexivity].
  match goal with |- context [set_level ?T level] => set (t := T) end.
  assert (T : hpk t = hpk s).
  { subst t. destruct (_ && _); [| reflexivity].
    destruct (ds_matches s =? 1); [exact (hpk_slide_hash s) | exact (hpk_clear_hash s)]. }
  clearbody t. destruct (configuration_table level) as [[[g l] n] c]. exact T.
Qed.

Lemma HDRP_params_pcore : forall gzh s level strategy, HDRP gzh s -> HIN s ->
  HDRP gzh (fst (deflateParams_pcore gzh s level strategy)).
Proof.
  intros gzh s level strategy H HI.
  pose proof (HDRP_deflate_core_g gzh s Z_BLOCK H HI) as D.
  unfold deflateParams_pcore. cbv zeta.
  destruct (deflateStateCheck s); cbv beta iota; [exact H |].
  destruct (_ || _ || _ || _); cbv beta iota; [exact H |].
  destruct ((negb _ || negb _) && negb _); cbv beta iota.
  - destruct (deflate_core_g gzh s Z_BLOCK) as [t err]. cbn [fst] in D. cbv beta iota.
    destruct (err =? Z_STREAM_ERROR); cbv beta iota; [exact D |].
    destruct (_ || _); cbv beta iota; [exact D |].
    cbn [fst]. exact (HDRP_hpk gzh _ t (hp_params_switch t _ strategy) D).
  - cbn [fst]. exact (HDRP_hpk gzh _ s (hp_params_switch s _ strategy) H).
Qed.

Corollary HDRP_params_pm : forall gzh s zc level strategy, HDRP gzh s -> HIN (set_strm s (cstrm_of_call zc)) ->
  HDRP gzh (fst (deflateParams_pm gzh s zc level strategy)).
Proof.
  intros gzh s zc level strategy H HI. unfold deflateParams_pm. cbv zeta.
  pose proof (HDRP_params_pcore gzh (set_strm s (cstrm_of_call zc)) level strategy (HDRP_hpk gzh _ s eq_refl H) HI)
    as D.
  destruct (deflateParams_pcore gzh (set_strm s (cstrm_of_call zc)) level strategy) as [t rc]. exact D.
Qed.

(* The firewall (as ZdHdrpApiU's, the CkELia pattern,                   ): this file's Require closure sets zify's
   division flag to false (RefDeflStored9, the RefDeflateHdr* files); a file that loads it for the HDRP steps saw
   true before. Put it back; the window's effective-[lia] print checks it. *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(* The opacity firewall (ZdDeqU's pattern): DeflateDeq and its kin in this file's Require closure make the arr_*
   operations opaque for every importer; a file that loads this one for the HDRP steps unfolds them (census
   e7r7d: J6B/IbPost6 through        's A_deffU). Put them back, after this file's own proofs. *)
#[global] Transparent arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
