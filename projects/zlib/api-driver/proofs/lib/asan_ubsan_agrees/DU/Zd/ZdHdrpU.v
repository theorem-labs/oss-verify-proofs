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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdHdrpU () := KReplay.lz_vm "#$AII:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!t+l<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqbC!tox:ds_pending!t/yC!t/,_buf_size!u|,4Init9Datatypes4bool!vD/!sF$5Logic2eq!s@4!s`-prod00!u:l:!u:&Hpk3hpkC!tF;3fst!sC<4neg!w~m9!ta&Lz=flush!w~t!t/'Gz;hcrc_updateK!zq?1K!wWA1!yky>set_last_!v$$!tq@3!sD=8positive!sK/!zQ81!sFB2C!zq78eq_ind_r!u|y7ds_wrap!t+y9ds_status!t-}gzhead!#50|gzindexK!#3V:!z]]2DU2Zd7ZdHdrpU8hp_hc_st!svqwr!svqgh!svri!#6nmslModelEqD!z4%_!#5;h!u/5fp!vwqfp!vw_!{&;DeqGzE!uz0!{5'!u2b;ZdDeqEarlyUDpj!~C&!#6M,!t-nEpj!u+'!t/yD!t/$head!t-yBpj_wrap!t+g!xY@7str_pre!t+l>!#@P&drpDef4HDRP!#6hyGZIP_STATE!|ej4F3IN!#D473and!#GO=2l!#@>@2!#>KF!sKH1!tR>t!#I?<pow!#FB;6option!#FDm!#CX+E!#KO&gzip!#Lc%_!#Iiy:BUSY!x~%!#I@8or!uZn!tI0;EXTRA!zJp3PRx!x><6eq_dec!u]26Specif7sum!#L?$!#DL73not!u|l7!u|&C!xV6!t3l!#=;,I!yf7fact!#D\l4Prog3blk!{uqInvBk2bkK!}=C1!sHD2K!{E;1!}yvJ!}y8_null!}~zset!#Iy~e;set!#@cc!#<D?5hcrc0!#<BsDeqCore4put!v9z8!wB%rm!xIzcset_adle!#QR}!u5p!#XL+:crc32_init!yKy9gzg_bytes!~><2!w]zNAME!#:\a!t/@=COMMENT!t2~e:HCRC!#>=7!#Y+,list!#>Cm!#fQ-h_extra!#=J;4land!tHu=!tH+_len!#3ys!#I=%7hstr_ok!u6u8gzh_name!t%u;gzh_commen!}izAzlength_!}q+!t6l6ZIface7!t0&!ym34Znat5Nat2Z9is_nonneg!#g8;6!sk9!#D~+of_natK!|FA1I4!sf&9micromega:ZM!s1';!s{%!uk$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#34<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!vY<8B!u#&C!y&@CZ!sT$Checker_sound!sXA=!sX0C!y><4find!#;o73and!#e9c!#Z'-@!#]D+!#Ema!#OI0=HDRP_at!#9/%!u#m<!#\+&!#AA_!t{1:hp_puts!#gDq0!sve!up/?!up'!#c:t>!vs,!xrf!t$3!#b'%!www!#kEp0!sve!ur/A!ur,!wyu@!vw/!w{r6land16!#8KE5!sJF3!thnB!#is,!vruA!t+-!vs&!#bT;add!#?9A2K!#8[?!#?9/2!#;=C5Psatz06!sOK!#;E<3nat!sEC1!t5K4!#<w=3P!#}}$!u|L1!#B7?3!#>YH5!#>YD7!#iG=N!wRF!t6$!#@[E3!#8Lq!#tc&!#6He!t%/H!t%-!$2n&!#7Tn;!#7T&pb!#?Ej9!sy+!swj7!#8N$p!tnnh0!ugf!#5S2!#zV|K!xt7!#6bx!{-,!#:WqJ!{09!#eEwDeqGz@!#g_0eq".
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "##A{p%1p'2g0000g001NS10g0034S11g003RS12g003oS13f1O1g005Pf1O1O2g007:S14Q14g007ZS15g0084S16Q!s%&1Q11O2S17!s-&8!s-&9g008TS1:g009lS1;Q10!sT$;!s]$0!sM&<Q!t+$!s:$<Q14O2S1=f0!s9$=g00:IS1>Q12Q13g00:gS1?g00<HS1@f4f3f2O3S1AO1S1B!u0$=gS1CO2!s2$>ES1D!s}%Q1D!tB%g00>eS1EQ1Bg00@JS1Fg00@hS1GO!t_$Hf2O4g00AMS1IO4S1JQ!sk4Q1BQ1C!sM%mS1KO4S1Ln010!s#$20000!s[5!t{$4Q1KO4!sQ-100O3O3O1Q1:f3O1O3f0Q!uh'Q1?Q1@f3f2f1O3O1O1Q!uS%!vS'5Q19Q1:Q!v|0!vq+!vf$!u25E!s}&5f4f3O3S1MO1S1NQ1FQ!u{'Of3O4Q1IO4!sg7N!us$!u@30!u@/4!u@%g00BMS1P!w?%BkS1QQ1BO1S1R!sp$!u6%DQ!yL$!s/$7!s/'1!sZ%DIS1SQ1OO1S1Tf0!w:$EiS1U!s:$!s5$GIS1V!sI&W!u$&!sv9Q1Sf4O1Q1Q!to$4Q1U!s/'V!s/%S1XO3i201zpB0120Q!u2$Q1U!u,&Y!u,GQ1TQ1QQ1NO1S1ZO4S1[f0O4Q!tl%XO3!t&1V!t&&\!t&@[!tS$!sy$]O4!sv%!sq4S!sq&^!tuGf0Q1ZO4Q1]!uw$!t'$!to;!|p$_!usIS!tu&`!t,$S1aQ!u$>U!t&&b!t&@a!sd%VQ!zj%c!sq8Q!sq&d!tuI`!sz%U!sz&eO4Q!t#:S!t#&f!t#Gf0!tX$!sz$gO4Q!t#?Vf!|=$!vsJ!sy$hQ1gO4S1i!t#$!vs;!s~Di!vo&!{e'!vk5!tiMh!vg&!|Y2!vg7!s{K!vc$!}Z;!t#-g00HjS1j!v\D!tG%!uK$!sy%!s/&!wH$O4O2Q1fg00ID!#9K&O6Q1dg00JT!s8/bg00Kd!s8/_g00M4!s8/^g00ND!yI$O6Q1Rg00Om!s5+Yg00Q=!s5+\g00RM!s5&S1k!xW$HO1g00T9Q1B!#7;+O6!{f$!sB%UY!sB4U!sB'W:!sB4Q!sB'XZ!sB4!#99'H!#9z,e!#9Q?J!#:P1eQ1k!sW-B!soLL!so3i211bn0112101020101pB2121Q!xR&:f2O1O2!sI00!sI'!t8<g00Z8f2f1f!#:A$!tB&1!tB&23beg!yg$2i231s!s1$3i243gzh!s3$4o").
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "#$+%p%1p%2p%3p'2g0000g001NS10g00[VS11f1f0O2g007ZS12g0034S13g00DIS14f1O1g00]3S15O3g00^Tf2!s9$_`S16Q12Q!sS$3oS17f3!s@$=gS18O3Q16g00`;S19g00`WS1:g00a5S1;Q1;g00aZS1<g00@hS1=O1!s$%S1>g005PS1?f3O1!th$b?S1@Q!s7%g00b[Q1:Q1;Q!s\%S1A!s6'!s%/!sx+O1S1BO1O2S1CO2!sw$84S1DQ!uz$c8S1EQ13O1p-!s6$ZS1Ff5f4O2Q!s?$p-0f0!u^%Q14!us&eCS1GO3S1Hg00fdS1I!sH,1O1Q!sC%JQ!v@'Q!vh+g>S1KO3S1L!sC$1f7f!u[%h`S1Mf1O1O2O2O2i201oi211zn10112000021012100i221xi231an200112200012012312!t|-7f5O1Q!wR&Q19Q1>Q1?f6O1O2Q!vp%6O1Q!v5%!sI07!sI-7!sI&Q!vQ$Q!vL,Q1Ff9f8!vG2HQ1IQ!uq&!uZ';f!su$!uU-!uK5!uA;!ta'9!ta-:!ta&g00ikg00EiS1Nf;!uc%2g00jKS1O!u}'!s@+3S1Pg00jkS1QQ1P!sw%!sM-<!sM+RQ1QQ1RO1!uk8>f=!ukF@!uk^!t`'=!t`+Sg00BMS1T!t`1O2S1Ug00kDS1Vf>O1Q1U!u&4f0!t{DB!t{Zi241ppB0124S1Wg00li!tT%!{_%D!s%5g00nWS1X!ta$X!wJ%!s0A3!s'/S1Yg00oiS1Zg009lS1[!uc-Q!u{%O3S1\O1Q1Z!s4%!};+Q!s=%GO3!{W&2Q1YQ1ZQ!sl4?!sl%]!sl%?!sl2]!sl&!y56Vf@O1!w6DC!y3a!u&9AO1O!s1$Z!s1%!u#-!sQ3B!sQ'!u;$VfC!yP6!se:f0!s`-!z$3!upEI!z$\51SpB1125f0!tt0E!tt$!tz8g00>ES1^!u5/2f0O4!u9-!t~'!uf,f4!sC+!#7~,!sX,6!s;2K!s;&1fKf!yo$M!#:Y$!uS9!u:,!wg=!u#03g011?Q13f0O2!u1-f0!}/$5i262rc!s2$6f0!w~<!s|21g011aS1_!s5$!s}-g012CS1`!x,$!ua-2!ua1Jf2!ua%2!ua%f0O3!t^%!ui7012!s+%3!#?V$i271d!xU&4!xU$1127120f1O1pB2124!uS'82_H!s2$8!sa%!s\$0!s#$!t'$0000i292H0!s^$9Q1Ff?f>O2S1ag012]f?f>!zs$6i2:2Z!tV%:!vH%QQ1SO1Q1T!{d$!v?/g014KS1bg015lS1cg017NS1df?g018jS1eg01:GS1ff>g01;fS1gg01=GS1hf>!sf$>eS1iO2O2g01@CS1j!tf%!#<\$8O2Q1KO2S1kQ!wK+Q1Wg01Ac!x1-kO1S1l!z83l!wQ/?Q1k!wR$!sT$!wS$=!s>$f>!#5=%!{,-?O1Q15!{B2?!xJ&S1m!s>3g01B=S1nO3S1o!sC6C^S1pO3S1q!s@3EBS1rO3!ug%S1sO2!sH%g00BkS1t!#6#$AO3pB1000!tw$s!wY$!sn%N!sG%8O3O1!sI-mQ1Eg01FcS1u!#3~&g01GCS1vfAO!#9r$9Q18g00GIS1wfA!#9>$9Q!s2%g01H_S1xg01I=S1yfBO1Q1:Q1<!s%O!#E6,!s$9S1z!xZ'!uF%w!uF+i2;1l!|5%2!|5';!~x$!u['og01J]S1{g01L=S1|!uP%!si$O2!sO'qQ!sG$MXS1}!sG6!tM'!}{,Q1bQ1cQ1dfAQ1eQ1ff@Q1gQ1h!ti%!zk$Q1jfAf@!zf5~!~_1AQ1~!z4&~!~a'!y60A!z$7A!sk+!s;3n!s;7p!#:d,!s8%!yh+!vw,t!x0%!y`1!sp-B!{D'20!s>5nO3S21!s>5pO3S22!s;2!tK+!ze0CO!ze52!#3O$!z`+Q1vfDO!z[,Q1wfD!zV-!sB$xQ1yfEO1Q!yQ5!t2'!yL?21Q1{Q1|!ss%!sZ$!yB+22!sB$}!sB6!t9%f1Q1`!ue,!t>$!x'3CO!x'6CO!x'6CO!x'3C!v^0fAO!#?H,t!sD%AO3g01O6fEfD!v7$g01P^S23!sK$j!s=%O2Q1>O2g01R6g01R[S24!sF&FfEO2S25O2S26O1!~d'1S;S27Q2!#Lf%3g01S[S28g01T;S29O1Q1uQ29!~x$TgS2:Q13f1O2S2;g01UES2<!#8a&UcS2=g01VGS2>!s;'W2S2?g01WQS2@Q2@g01X1S2Ag01XQS2BQ!sQ&Q2?Q!sG$Q!sB$Y5S2C!t^%Y`S2D!u<$8O2S2Eg01ZCS2Fg01ZjS2G!sA$=O2S2HO4g01[MS2IO7S2JQ1_Q2@O1Q2JO8g01[m!t<,AO2S2Kg01\Of0f2g00HjS2Lg007:S2Mg00AMS2N!y}%2Mg01]Af0f2O2Q2NO3dg01]m!td%f1O3O4S2Oi2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?!sr$9Q18f0O2S2P!s3&!w1$Q!zK%pB112?f0Q27Q!xG+HfGO2S2RO2O1f1O2i2@7__arith!t5$@i2A4cstr!s4$A!|p&!yN%25O2O2S2SeQ2Sg01^LS2T!zU+!#5g+G!#5g%F!#5g%FO!#5g$S2UO2S2VQ1jfGfFO2S2WO2S2XO2S2Y!ww&Z!#5y$2[O1S2\!#5|-GQ2[O2S2]Q1MQ!sF%^O2Q1T!tN$K!s+$2Q13f0!s\$!vF$1Q2L!sE%O2Q2\g01^gQ!t2&O6S2_Q2TQ2]Q2^g01`C!t2$Q2_!s{'tQ2ZO1S2`!t'0A!t''S2a!sP-YO1S2bQ!s:0XO1S2c!s:1VO1S2d!s:/!v@$2af2Q2dg01aXfFQ2UO2O6Q2cg01c0Q2WQ2V!s8%bg01dBfGQ2X!s7%`g01eRQ!va&O6!t4$[!|^$fm!ud,!t='N!uK&e!s4$Q!uN,8O3S2fO1!uS'g!sX-!uS$hQ!s:0!uS$i!s:1!uS$j!s:/!uS%gf8Q2jg01hG!uS-ig01ia!uS/hg01k3!uS-eg01lC!uS/N!uS'm`!uS5w!uS&k!s4$!#9,2H!#9,$2QQ19f!#8t&I!#8t-2f!#8e6!v-%l!t3'8Q2lQ1vfGO1!t2-!s30!tJ1f0!#:L,!{M$m!s4'!tQ$J!tQ&S2nO2S2o!#:M+8!#:I9f0!t,'g01o<!sk&!uU&oQ1@Q2n!#`Z6!s%5B!#BT;2pO2O2!vY$3Q28Q!#8--Q2;Q!#7r%Q2=!#7=820NS2q!sB7Q2Jg0212!sB7f3O6O7!#73+!sg:!#8Y7Q2C!tz$EQ2FQ2EO4Q2IO7Q2JO7O8Q2KQ2O!#6l$!#6`$!#6W$!#6O$i2B4__p!{c%B!uk&16Q2P!#Sl$6Q2mQ2Q!#>$&!#6[$!s+$Bf0Q1@!x8&L!x8+rQ2pO2Q2rf1O3!#6Z$!#Ml$!t0$;f0O!#4K'8!#R;01!z4&2120Q2kg021V!{g/w!{g&234!{g,!{i,?!{i&s!u8&!z8,7!#7J+H!#7J%G!#7J%G!#7J%O2S2tQ2RO2S2uO2S2v!zo&w!t6%1S2x!#BH$2xf0!#?&$@f0Q1CO2S2yO2!#6u%!tZ&7!tZ&z!tZ,2PQ19f0!tv$wO1S2{!sl&Q2{!#do%!sj1?!#4+%|!uF6!sh%}!t`&}!t`&!tV8!sj$~!tV9vO1S3!uD'Q30!tV;XO1S31!tV7!sh$!sf$9Q32!tV?!sj$3!tV9uO1S34!tV+4!tV0S35!sm%g024QS36!su$VO1S37!#=8&W!sb$!sO'!sz$!sG$8!u&3!sd&tO1!sa'RO2S39O2S3:!u=&:!u=4S3;!t$+fFO1Q!s6,7!#=}$!t43f0Q!s{%<!s{&<Q1?fG!#LT$!#hR%!z:$!w70!v=%!u_$nS3=Q29g025NS3>g026:S3?!sD%6cS3@!s1%7LS3AQ!s%-g027kS3BO1O1S3C!s,%!#JF$!se'8J!s-%9!t;%0@J!#QC$2Q!s|$!sn$!#oV$3EO3!s;'BO2S3FO3O!sa$TS3GO2Q!ts$Q3>!t&%!sQ'D!t;'!s7'C!s7,EQ!sk%O3Q!sh$!#6_%!s7$!#Gk'2:!s^$!#Gn$!#Jy$!s2%3O2O4!#7$A!#5{G!#G7$!#rD%2S3H!#63&!#7#'!t&V3H!t&$!#HV$>O2S3I!s}g!t{&<!t{+Jg02:^g02;E!sF$!t?%AO2g02;h!#:z$3!tH&S3K!uJaIQ2FQ3J!u?hHg02<!#:A-!#;5B!#;LZg02<m!tA%Q3HO3S3L!#;\'!ud@L!ud0O7Q3KO7O8!s$'!#<;BC4__x!~-%Ci2D4__x!#G[$!wi%!#3y$QQ19f!#Q;$Q1@f!#5E$Q19Q1>f5!#A:&f4Q!#vv'!#3^,5f6O2S3M!#3]%Mf7!#:'&7!#3S'!#=?%!s+;!#=W&C!s+$Df0!#4;&39Q17fGO1f1f2f<f=fAO8!#=Y$Q37g02=P!#FC+38g02>k!s7-1g02@O!#FT,33g02Ab!#Ff-~g02C!#Ff-|g02D!#IL-zg02ES!#>6,2sg02G1!#>H-7!#>H&HX!#G1-?!s='J5!s=-2^eO4O4i2E2L!#?D$Ei2F3L12!s3$Fi2G1W!s1$G!wp$8i2H2HA!s2$H!#gW'1100001!#gW+!#@c$O3Q1ag02K[!#gJ+!s`$:f0O1i2I1si2J1ei2K1n!#h|%I!#@|&J1112Ki2L2s!su%Li2M2B!yU%Mi2N2B!#Bv$N!#i-<!sF$9i2O2P!s2%O!sREP1!u`%Pi2Q1!#j8$Q!s+$Ii2R3gzh!s3$Ro").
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
