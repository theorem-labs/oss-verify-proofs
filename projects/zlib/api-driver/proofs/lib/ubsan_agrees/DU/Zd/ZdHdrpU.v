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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvKeep DeflateSetters DeflateParams DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeqCore DeflateDeqGz DslModelEq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateHpk DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdDeqEarlyU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdHdrpU () := KReplay.lz_vm "#%28I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel8GzHeader9gz_h!s0$00!t#g<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqbC!tjs:ds_pending!t&tC!t&,_buf_size!ur,4Init9Datatypes4bool!v:/!sF$5Logic2eq!s@4!s`-prod00!u5g:!u5&Hpk3hpkC!tA;3fst!sC<4neg!woh9!t\&Lz=flush!woo!t&'Gz;hcrc_updateK!zX?1K!wHA1!yWt>set_last_!uv$!tl@3!sD=8positive!sK/!z=81!sFB2C!z]78eq_ind_r!uwt7ds_wrap!t#t9ds_status!t%xgzhead!#4[wgzindexK!#3-:!zDX2DU2Zd7ZdHdrpU8hp_hc_st!sqlwr!sqlgh!sqmi!#62hslModelEqD!yi%_!#4\c!t}5fp!vclfp!vcZ!zZ;DeqGzE!uk0!ze'!u$];ZdDeqEarlyUDpj!}d&!#5d,!t%iEpj!tz'!t&tD!t&$head!t%tBpj_wrap!t#b!x@@7str_pr!#@A<3nat00!#>F;7nat_ind!#@G<list!#A%93and!#D:=2le!sB<6of_nat!v-g>!#AF&drpDef7hstrlen!v0=sum!#Bhh!#@-+8str_loopK!vF<!#=M<!wi$!sE>sum02!t~q7buf_get!tCA!#Act8put_byte!t$t;set!#5#'!#Kd;add!#C#?2!#7dd:hp_!}K&!sse5!ss$!sni!#:9f5hp!#=sg!sn$i!wn34Znat5Nat2Z9is_nonnegK!#4H@2I4!sk&9micromega:ZM!s1';!t$%!ts$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3P!#IO$!spI2!#3Q@2!u]N1!v}B!tb76VarMap1t03!sD@2!sD@1I!sD?!wq75Tauto8GFormula08I!vNC7!sQ'0C!su;5eK!#;E?uni!t\?4ki!#8&$!t|D4K!t|L1!y@>5PExpr!z]F3Op2!xM/!#Q#<!ye=!ut%!y:=6option!t\8!uv35!uKE1!uKI3!t<F3!x_<8B!sJ&!sH6!|4-CZ!sT$Checker_sound!sXA=!sX0C!{D<4find!w^G1!#:f;8eqb_spec!zv<7reflect!#@wX!#FJ4A!#IT+!#JToA!#HM+!s~p?!#HJ&!s|p9pb!#W8]!sv9!#W,\!sv57pb!#Z%$!#E\7no!#?0e7hstr_lt!#Il=t!tM86!#\o$!u_i:!vW$!xHnB!#Pq,!#Z\'!#4;F!#5,E3!#_w;tran!#]soDeqGz:!#KS&_S!#G0<ltbI!#7}B0!#8GC!#J@g6ZIface4Z_OK!v't9hcrc_room!t%g!#Pz14HDRP!#RB<eq_dec!uIo!#b@$NAME_STATE!x126Specif7sum!#nh$!tJg!#PD+B!#s&&nam!#s/%!#n<<sn!#e2t=COMMENT!us8!#e5%or!umi!w91GZIP!tD%!t&t;EXTRA!t'z:HCRC!t&m!#z&-h_extra!{e<4la!xqi!tC+=!tC+_len!~-v!#:{$ok!u+p8gzh!|@$!s|p;gzh_commentK!{o;2!s@<1!}o<6length!#3@p6gz_st!#t&t:set!#Bpc!#@i&;!#;~'hp!ste?HDRP_at!wk'!sx]!#@6-@!#HV+!#E_n>!#GU&!s{o@!#IR+!wik8!}W&!#LDm!#C|&!tq&!|?79False!#F<`!u8'<!y,'name!#:`74True!#k895!tX$!#Bw3!s_/1!u985proj2!#@9>b_eq!vti:name_othe!#bPfHSTEP!sne4F3IN!#G5<pow!#5HpE!#Ab&gzip!$6u%_!$4,t:BUSY!#=v\!vB13PRx!tpg7!tp&C!uz6!t-g!#}d,I!w,7fact!#Mmg4Prog3blk!y2lInvBk2bk!z'qJ!z'8_null!z0oDeqGz5hcrc!#H0g>!s},Core4put!$1`t8!#>`$rm!}1ucset_adle!$5jx!u'k!$<P+:crc32_init!y,t9gzg_byte!#WvtAz!#Ei$_!t1p!#Vt%7z!#Fn\!#6<0=!#=p&!#M,$!sv\!#<9-<!#Bv+!x{Y!tq1:hp_puts!$7Rl0!sq`!#EY2!#D\'!ucp!$9Dk0!sq`!uc/6land16!#arD7!$$==N!$$=^!#jK2!$7z&!wBa!s|/H!s|-!$M0&!xIj;!xI'pb!#Jse9!st+!sre7!y>%p!tdih0!uXa!#iX2!$=OwK!xV7!#s's!z^,!#QWlJ!z`9!$JPrDeqGz@!#By0!#N&^!#H}'HIN!tvo!#bl$ds_bi_vali!#f>t<cs_avail_out!$\qf>Ref!t/&Hdr26f2_out!#g#h!t&27f2_sp!#l=u<FINISH!#O'%!#_}:4and!$^Xt;!wW+i!#d~g!#O`&:err_retur!s}h!#C2%;Z_BUF_ERRORK!yT}1!t&~3!t&~!$Cjg!$aT,>hpk_!x7-!#yB<eb!ySo4RANK!{Qt=ds!$M_q!zT&8Z_!}x%!#:3hN!#:36!$Qls!$Tw0counts!xO=minC9!tFU7Dsl!vN$ZArmsD>dslp_bi!$I8$!t=>su!#5@t<ds_looka!$0<lGpj!sy,!witFpj!#<w'!t'-!$qos5cstrm!$86jBpj_strm!$Zbw!zm'!t&-!$;$;min!#=E$!sH;>pow_po!$JE&!sN<:pow!sJ&!$/W;:comparison!$Wv=7!sL%e!$?eE!#P$E4!smF7!wB]!#KM-fp!#KMZ!z8@8ds_level!~Ku!#a'%ategy!t+g!#_&+Cconfiguration_tabl!$W3tDset_max_chain_!#}$l!t40>set_nice_matc!t-zgood!t-zB!vD'lazy!t2z9set!zcz:ds!u'%e!|iu;!v9%!t'l!#gj,slide_hash!t#rclear!t#l!#FF2!u,q!t+3!u2q=!t+&ParamsDd!s4/_switch".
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "##A{p%1p'2g0000g001IS10g002jS11g003HS12g003eS13f1O1g005Af1O1O2g006fS14Q14g007FS15g007`S16Q!s%&1Q11O2S17!s-&8!s-&9g008@S1:g009SS1;Q10!sT$;!s]$0!sM&<Q!t+$!s:$<Q14O2S1=f0!s9$=g00:0S1>Q12Q13g00:NS1?g00;jS1@f4f3f2O3S1AO1S1B!u0$=DS1CO2!s2%bS1D!s}%Q1D!tB%g00>BS1EQ1Bg00?bS1Fg00@@S1GO!t_$Hf2O4g00@eS1IO4S1JQ!sk4Q1BQ1C!sM$AES1KO4S1Ln010!s#$20000!s[5!t{$4Q1KO4!sQ-100O3O3O1Q1:f3O1O3f0Q!uh'Q1?Q1@f3f2f1O3O1O1Q!uS%!vS'5Q19Q1:Q!v|0!vq+!vf$!u25E!s}&5f4f3O3S1MO1S1NQ1FQ!u{'Of3O4Q1IO4!sg7N!us$!u@30!u@/4!u@%g00AeS1P!w?%BCS1QQ1BO1S1R!sp$!u6%DQ!yL$!s/$7!s/'1!sZ%C\S1SQ1OO1S1Tf0!w:$E7S1U!s:$!s5$FRS1V!sI&W!u$&!sv9Q1Sf4O1Q1Q!to$4Q1U!s/'V!s/%S1XO3i201zpB0120Q!u2$Q1U!u,&Y!u,GQ1TQ1QQ1NO1S1ZO4S1[f0O4Q!tl%XO3!t&1V!t&&\!t&@[!tS$!sy$]O4!sv%!sq4S!sq&^!tuGf0Q1ZO4Q1]!uw$!t'$!to;!|p$_!usIS!tu&`!t,$S1aQ!u$>U!t&&b!t&@a!sd%VQ!zj%c!sq8Q!sq&d!tuI`!sz%U!sz&eO4Q!t#:S!t#&f!t#Gf0!tX$!sz$gO4Q!t#?Vf!|=$!vsJ!sy$hQ1gO4S1i!t#$!vs;!s~Di!vo&!{e'!vk5!tiMh!vg&!|Y2!vg7!s{K!vc$!}Z;!t#-g00GnS1j!v\D!tG%!uK$!sy%!s/&!wH$O4O2Q1fg00HH!#9K&O6Q1dg00IS!s8/bg00J^!s8/_g00Ki!s8/^g00M4!yI$O6Q1Rg00NX!s5+Yg00Oc!s5+\g00Pn!s5&S1k!xW$HO1g00RUQ1B!#7;+O6!{f$!sB%T0!sB4U!sB'UL!sB4Q!sB'Vg!sB4!#99'H!#9z,e!#9Q?J!#:P1eQ1k!sW-B!soLL!so3i211bn0112101020101pB2121Q!xR&:f2O1O2!sI00!sI'!t8<g00X@f2f1f!#:A$!tB&1!tB&23beg!yg$2i231s!s1$3i243gzh!s3$4o").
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "#%>$p%1p%2p%3p%4p'2g00YYS10g00Z8Q!s-$00S11g00ZYS12g002jS13O1g001IS14Q13g00[9S15g00[TS16g00=DS17g00FRS18f1O1O2S19Q16Q!s5%g00\0S1:g00\PS1;f2O!sK$O2S1<g00]kS1=g007`S1>Q!t4$O2S1?Q14p-0g00^JS1@f5f4f3f2f1O5Q!sN'p-0f0Q!t\$7FS1A!to%C\S1Bf1O1Q1Bf5O1O3Q15Q!sD'BCS1C!sD%C!sD'!sA&E7S1D!sA%D!sA%O2O2i201pi211ti221zn2001120000120121122S1E!t1+Q1Bf0!tJ%3!tJ0Q1C!s?%C!s?4D!s?%D!s?-6Q17Q18f0!vn%F!vn&!sN$:Q1;f4!vd'!s$%S1Gi231x!tm&300021!tp$0121pB1000i243begpB1124i251s!s1$5i263str!s3$6i273gzh!s3$7S1Hi281fpB0128Q11Q12Q13O1!wF%Q!x/$_aS1I!us,2!us%2!us4!s?$!s,$O3S1J!us,!s?$D!s?'KO2g00GnS1L!sx,O2Q1IQ1JQ1KQ!s>&C!s>'L!sm,O2O4O4Q1=Q!yV'Q1@g00`<S1M!yW/EQ1G!vI9ei291G!ug$9!s+$4!s+$5!s+$6!s+$7Q10Q1H!v,:AeS1N!tQ+O2S1O!zo$?g006fS1PQ1Og00X@S1Qf4!t_$3S1R!{;+Q1Of1Q!sM$f2g00`[S1S!ss%!sQ%TQ!sj'3HS1Ug00a:S1Vf7Q!}6,WQ17!vf$bPS1X!sd%g00=bS1YQ!~$'boS1Zg00dIS1[f1g00efS1\!}n,fCS1]g00@@S1^!}j'_Q1WO2S1`f0O4O3Q1@f:f8f7Q!s8$5n010!s#$!|1$i2:4stopn0112:!s<&1i2;2s1i2<4beg1!|`0112;12<!wb-!s:$012:Q1O!xH/f0!~f4!zC,!~\&6!zC4!~W&6!~W,Q!~R,6!~R'!~C7!~@74!~@;4!~@;!s?,!~155!~11!~%;0125g00fa!yT'!t3$>!s%'3Q13O2!s',S1ag008@S1bg009SS1c!z#'c!vk$PQ1RO3O!{,$b!}n'Qf5f3f2O3!zz%Q1PO2!s1+!t?$aQ1bQ!sr4f0!sq,!#6\%!}C/!sg+!{J$!{X7Q!{F'Q1UQ1Vf;!{<-d!{<$Q!{7'Q!{2'Q1ZQ1_Q1dO2S1e!zV,>f<f;Q!s8$!zV2!zN1!z@M!z/C9!z/;9!z/89!z/S7!z/;7!z/;7!z/>8!z/Gi2=1PpB112=f0!w?$!w}+!xw?!wc$!y$$1!wW%!y+'9!y+8!xv'2!xv&3!xv3=!xv-f!xvBfO2S1g!xv,@f>f=Q!s8$!xvT!xbE=!xb;=!xb8=!xbS;!xb;;!xb;;!xb><!#3kH112=i2>1b!s1$>f0!xbP!wX+f2f1O4!xo1<O1O3g00gnf3f=f0!vB,Bf3!vq-g00i6f4f>f!ve-Cf4!us%>!sI&j>f5f?!#4X$!u}'5!u}%?!sI&kFf6f@f3!sI,8f6O1Q18f@!vH%P!zN1!z@$0Q!#<e'8!sJ&!zJ'CQ18!|K$2S1h!zJ$S1i!zM:[f8Q!#<B$8O1Q1]Q!#<8&Q1hO2S1jf7!ze'FfDfCQ!s8$!ze@!zQEE!zQ;!s?$S1k!zT4E!zTSC!zT;!s?$S1l!zW7C!zW>DO1O1S1m!zZCf5Q!#EE-7!t]%A!tD%n!t`0!sB$C!sB'o!t`0!sB$D!sB'p!sB$!#HC&7!xI%q!tr&7!tr+B!tr%rO2S1sO2S1tO2S1uO2S1vf3!tf$oQ1uf!#F+$pQ1tf1!s1$qQ1sg00lNS1w!so-x!tB'!sx$y!z;$3!#B{$m3S1zg00mSS1{g00n?S1|g00nkS1}!sI%oTS1~!s1$10=!s9%?b!yv&S20g010^S21!sH%1GS22Q22Q1M!tJ$23O2S2!z8$}Q13Q!sN$!sF+2!s6&1MO2S25O3S26O!sm$fS27O2g012RS28Q1{!v_$29Q12!s3$g0132S2:!tD%3PS2;!~f$O2S2<f!sE$nQ13O1O4S2=g014LS2>!s8$g014jS2?g015NS2@!s;'69S2Ag016XS2BQ2Bg0178S2Cg017XS2DQ!sQ&Q2AQ!sG$Q!sB$8<S2E!tU%8gS2F!uF$^O2S2Gg019JS2HQ!s<$g01:1!vV+IO4g01:VS2JO7g01;6S2KQ2BO1Q2?!t9:;XS2L!sB7Q!tl9Q!tg'<<S2M!tg$7O2S2Ng01<_S2OQ2IO4Q!tP&=FS2P!sm7f4O6S2QO7Q!tp+!t=>Q2NQ2OQ2G!t$&S2RO8O8g01=j!s\,CO2S2Sg01>Lf0f!#Mu$Pg00@eS2TO2!|O$Pg01?>f0f2O2Q2TO3dg01?j!u>%f1O3O4S2Ui2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x!#F_$Bi2C4__x2!s4$Ci2D4__p!sB%D!|5+!~+%f0f!#3\&6Q17!z%%Vf3O2Q2V!#RX$!s++12B!s+$C!s+$Df0!~A&CO1Q1mO2!s2+8f9O1f2fAO5i2E7__arith!tx$Ei2F4cstr!s4$FQ1xQ!}q-!s%$zQ1{Q1|!|i'4Q26O3Q27O2Q!|B+!|?'Q!|:$Q2<f1Q!|:%3O2O4S2WQ!{~&!z6:!x[BGQ!{F-@I!{F+X!xm+YQ!{?AQ!{:;!zK95O6S2Z!tdBXQ!{C/S2[!z{LG!s`2\O8O8Q2SQ2U!yx%!yl%!yc%!y[%!yS'G4__x3!s4$G!yY4!y\,2O3S2]Q15f4Q16f!#4c%^O2Q16f2f3O2S2_!yg@G!ym07!yd&!ym-m!yp/6!ye%!y]%O4!s$%!{-$nQ1vO2eg01@nQ1VfB!#:4+2`!#U1%1APS2a!#:o%!s<%3Q1U!s1&2S2bO2Q1iQ1PQ!sM+1VfD!tP&O2!sX&!#A/31!#@X;;!#@X%;!#@X-S2cO2S2dQ1VfF!sD&O2S2eO2S2ff:!#@l&IfGfFQ!s8$5S2g!#@o0!#@aDH!#@a:!s?&!#@^1!s<$O2S2h!#@a8S2i!#@d6F!#:l$j!#@g6!sB&k!#@g6!sB&l!#@j9G!#<a$!#@j,S2n!#@m91!wr,EQ18f:!wr+S2oQ1N!tc%Q2dO1S2p!s4$!u>,!wo&<!wo&<!wo/O2S2qQ1VfG!sA&!s9%r!up0s!st+f0!uk-t!uh+Q!sW%!ui&O2O!#7I$2!th'D!th&u!th&!sx-!u,$q!vk0v!t:,!vc+w!s{5B!s{&x!ue/f0!u--y!t:$v!tu-q!w`0z!s{5C!{-%!v^1!s]%!s}+{!s}$tQ!sf7D!sf-!sO%!yH+<!u[0|Q!uJ8!se/!u5%|!yn,<!w':!#Fx,!se$!#Ib6!s?$!#Ib&2}!s{,!s?$!#Ib%S2~O2f7Q1IQ2}Q2~f6f5O4O4Q2xg01B3S30f;Q2cO2O6Q2ug01CKS31!s:-pg01DcS32!s:,1BQ2fO1S33g01F9S34Q2dQ2e!sC%D!sC&5g01GIS36!sC/C!sC&7g01HYS38!sC/!uS'33!uh637!ud+!s8'5Q!#LA-ei2H1V!v`$Hf0O1g01IgQ2o!s0$J@!#4d'Q!#Hj$FO1O1!#7g&:!s8+S39O2!vg$!#=z61~Q13Q20!#Gn+23O1O2S3:!#H1+4Q25O3!#>H&!sh23:!#>d6!#>f-!#>OD!#=h[!#DeE!#>v'3;Q!#=M0!sz:RQ2\O7!#=<J!#=4$!v~,2]!xP$6Q17!#CQ$^O2!|3$VQ2_O2!#<u@f0Q18fGO!#6~&H!x/%<Q18f=O1f6fEO5!#<l-f0O4g01KJS3=!x|'39O2fIfHfGQ2rf;!#=1%!#=n%Q2rO1S3>O2Q16Q3>Q!#8'$!#n91fKfIfH!#7;%=!#7;%=O!#7;03?Q1VfH!sA&O2S3@O2S3Af<!#uA5!~],!#;^$!t&&@!t&&@!t&3BQ1VfK!sA&O2S3CO2S3DO1S3E!#<>7Q3DO!#<?5!s=$S3F!#U{51!#U{;!tk&>!tk&>!tk3GQ1VfI!sA&O2S3HO2S3IO!#VX8Q!s@4!#<m&!s@$S3JO!#VZ:I!xn%KO!#VZ8112011!#u~'g01KfS3!#sm%Q3AO!#8u'!xl'!t?%M!xl&MQ!t%%S3N!xo3MfKfJ!u~&?!u~&?!u~3OQ1VfJ!sA&O2S3PO2S3Qf>O5S3R!xrKB!t,&B!t,/S3SO2S3TQ1VfM!sD&!tC%UO1S3VO3S3W!xu3f4O3S3X!xr5UO1!xoN3EO3S3Y!x93f2O3S3Z!x643F!x-<K!x-%[!u0%\!x1E!#;u$f0!x-$?O1Q38Q3?Q3@!#9F'!x8+AO1S3]!x8&]Q3<!}~7LfJfIQ3If=!}JMA!wV&A!wV1^O2S3_Q1VfL!sD&!uL%`O1S3a!}J:_O1S3b!}M7`!wYP1BQ3Q!|n<O!|n<!sZ,!wc5J!wc%c!|kIQ!|f%3J!|a4QO1S3d!wO&dQ!sw%!wO3NfLfKQ3Df?O5S3e!wRKC!wR&C!wR1fO2S3gQ1VfN!sD&!wR%hO1O3S3i!wR8gO1S3jO3S3!#du0!|D%lO!#dsJ3aO3S3m!wP43bO3S3n!wN3!|E%o!wK:L!wK%p!u6%qO!#do9!|07DQ3GO1Q36Q3GQ3H!|0$!#4w1!#436!#3=4!v<$TO1S3r!zh7!s@$s!zkA!#344!s{$B!zW<!s@%!~qG!z7'd!z7/f0O2S3tQ16f0Q!#3f$!z03OfMfLQ3`f@O5S3u!z0KD!z0&D!z01vO2S3wQ1VfO!sD&!wx%xO!#R=8Q3w!#<}8wO1S3yO3O2S3z!#77JV!~W6!ws%!vy23s!~M<!#ge$3{!~K'S3|!#72J8Q3OO1S3}g01LBQ3OQ3P!#7703}!~^&}!~^7!~N7!}[%3!#o83!}^&~!z-B!}5$!|{5!sg$_!yr%q!yrME!yr/!uf$_O1S40!uK%40Q!}W&41!y|3PfNfMQ3UfAO5S42!y|Af4O3S4!yE81[fE!z8&E!z8044O2S45!yc8!s=%S46O!#4jIf2O3S47!yb5j!yb7~!yb<N!yb$48!y`&49O!#4dKB!~Z$Q34Q3BQ3C!#=n4BO1S4:!w@&:!~;7!~'G!|v$4;O3Q!|t4!#us<Q3T!yQ%|!yMIb!yM4TO1S4<!u3&<Q!||%S4=!yM3QfOfNQ3hfBO5S4>!#4KE[fF!y6&FO!#E]04?O1S4@O3S4A!{|$!#D/44?O!#xuN4;O3S4B!ss$!#Cv5y!y-<O!y-%C!tf%DO!#:lMCfAO1Q32fAQ3^!y+$!|{2!|kCQ1B!{w$S4!#M7&kQ!|$M!xl$g!#7s'lQ!{:E!xt's!xt4gO1S4F!xt&FQ!|6%!xq3RfPfOQ3xfCO5S4G!xqHG!xq&G!xq1!~d%H!s[-!#e<'G!sB%IQ!#@oM4EO3S4J!su0!#=h$!#\q%4K!y1$!#@b:P!xt%L!xt%M!xt;0!#@b6f!~{$1fBQ3S!xt%!|J1!|:7!{]%!up3F!#616!#`#+!v$;!{]%!un3D!#@W9!s?&!{Q=0!yE34!#zn$5Q!#@L&!|<%!y43SfQfPQ1ZQ45Q1VfP!#8g%O2O2fDO5S4N!yGHH!yG&H!yG5Q!#k%:!x~5@!ur%!#ja$!#jK;QO!$3h,S4O!xbJ3fg01MSfCQ3f!#?;1f!#?;%f!|Q7!|A7!{j%4I!xe4G!xeD!{U$!{?%!xR3!#c%$!{/G!xR';!~q044!~i&4Q!{{%!x[3TfRfQ!x[$?Q1VfQ!#84%!x[$EO5S4P!ua6!#?,6fI!{[8I!utD!#>Q4!#3B&!v/7!s?,!xt5R!~[%Q!xw'!~XKBfDO1Q30fDQ3v!xv2v!xv&v!|;74NQ!#rr$2jQ!z3=S4R!t@%f0!#gU%P!#gU,4LO2p!#yQ-!$/>+Q!#}fcg01Nl!#{H+!#fiC!#g3Z3;Q2Z!#f^E!#gZCg01OS!u2%Q!$-d%!#3A'3S4S!u?+!sp?4S!#~6/!#gw$!#gyN!s+$!#~/03=f0f1O!$-K$3f1!$=q$!#Oy&4O2f5O2!yN,1\f!u1-S4T!}=&Tf4O2!#hY3!#~VD8fQO1Q4QO2!s2,!#<|%f;f@fOO7!#~X/1Q4RQ4P!$Qv-!zx/f!#|+EKO!#Pm8!s?'!~G2KO!$=dQ!#f2:f!#f1:!s?-!~Z5TO!$]204U!}C9!u|0!$@eEV!u|;V!u|8V!u|ST!u|;T!u|;T!u|>U!#5X$V!#5XBi2I2IH!yx$If!$Mx1!v0CL!v0;L!v08L!v0A!t<-1!t<7W!t<;W!t<8W!t<?!uf,!u`%!t<5M!t<;M!t<8M!t<'!sr0!$bl%N!sr4!$bl%N!sr1!$bi%!s<$!sp23!sp%Y!sp4!s?$C!s?'!sp'!s<$D!s<%O2O2f0!sq,4!sq%P!sq45!sq%Q!sq1!$L=%Q!tc4C!$L5$CfR!sW1!s<$D!s<'!u:-!$GS%]!tG4!$GP%]!sn1!$GJ%]!u:5C!$L<$!|$+!sX'9!sX%U!s<%!$${,:!tH%`!tH4!s?$C!s?%S4W!sq,!s?$D!s?'XO2g01P6S4Y!sx1V!t#+f5fRO6Q1IQ4WQ4XQ!sP&!t1+V!t8+f1fQO6!sG'!t9+V!t@+f0fPO6O4O4i2J2U!$91$Ji2K2U!$'P$Kf1f0!{?&00!#],%!s/%i2L1H!sK$Li2M2U!$@C$M!sW=!sF$Ii2N1e!s1$Ni2O1u!s1$O!s\%i2P1d!|S+1!|P%P!|S$0120!#3z$4Q4U!|U7JO!|U:!s?3!|X+!s?,!$q},Q!#4w+!|o7UO!|o:!s?3!|r+!s?,!#S6%!$l>&6!s2&!#6E%V!#9C0!|V/!}I&!#5[4!$Uz%!#3H2D!s?%D!s?-!tJ'4!tJ-4!tJ+X!tJ/!}`7!#3^2!}c+N!t045!t0-5!t0+Y!t0,!vu0!}y$!#3t6!~P&!s?3!~S+Y!tG46!tG-6!tG+Z!vu;!~k+!#4M2D!~R%!#47%!t108!t1-8!t1+\!uR8!#3''R!sm49!sm-9!sm+]!sm'!v?0!~]&!#4y4!~L&!s?3!~D+]!tE4:!tE-:!tE+^!v?;!$6F'T!sp4<!sp-<!sp+`!u7,!#5h,=O!#5h9!s?$!#5h'!#_^0!sB$!#5k'[!tK0!$,S$4\!tN&=!tN+a!#?o$]O2S4^O2S4_O2S4`O2!#5X&!t[+!#6K,9!#6K'ZQ4`!#6K+!tl&!#6K,5fQ!sP&[Q4_!#6T+!tz&!#6T,1fP!sP&\Q4^!#N>%!tl&a!u?&!tu%b!#If%!$5^%!#NC+;Q13f1O2!#NJC!$4C<!$L+83O6!#MJ-R!#KiG!#K]'5Q3tf!xj'7f1!#Jt,!#Jh&!#J\+?!w`+c!ur%cO2!s>&f2O3!#JZ-Q4aQ!v'+!v-7=!v#[QQ2\!ug/\!#NRM!#NL-5f2Q16!#NN$!uv$f1f2!uu6C!$M14?!|<$4c!ur,4!#MN/!$M$%i2Q2U!$|t$Q!#<w$!#<:AL!#=9B!sL-!#=-C!#<v%0O!$m4&501!#lx,Pf1O1i2R2s0!u+$R!s+$I!s+Yi2S2L!$X]$S!#X&/2gQ2iQ!$JQ:!#>u$Hf0O1i2T1ri2U1nn10212>12T!t~'N1112Ui2V2b!tz%V!s+$T!#\t0PQ1OQ2b!$Oj;7!#b$%7O!$iD02`O2S4df6!$OV&EfCfBQ!s8$5!$OSR!#e=2!#@B'!$::7!s<%O!#OOM!$#v2!#OO'!$$7:!s?-!#OO4CO!$paEen0112>010!s7$i2W3Pgi!wH$Wi2X3Pg!$\L$Xi2Y3Pw!$\K$Yi2Z3Ps!y%%Z!wo5f1!$nc+3O!$nc0>Q18f!$EZ$4e!$v/>[f3!xB&3!xB24eO2S4ff2!xB'Af?f>Q!s8$!$n`a@!xP;@!xP8@!xPS>!xP;>!xP;>!xP>?!xPH!}=$=i2[1c!s1$[!s+$>i2\1a!s1$\!#3s,!#I@8!sF8012>f1O1!xt$!}q%=Q1@Q22f6O1!%4E+g01PTf6!s7,O!%3v$!%46;!#58,8f0O!sH%8o").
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "##<fp%1p'2g001IS10g01R0g005Af0O1g00efg003eS11!s7&fCg01:1g00@@S12O1O1O2O2g006fS13Q13g007FS14g007`S15Q!s%$g002jS16Q16O2S17!s-&8!s-&9g008@S1:g009SS1;Q!t[%MS1<Q16O1Q13!so$0Q!s7&O2S1=f0!s>$=g00:0S1>g003HS1?Q11g00:NS1@f!tr$g00=DS1AO2!s2%bS1B!ss-g00>BS1CQ!sV%g00?bS1DQ!uW$2S1Eg01RoQ16g01SQO2S1FO4S1GQ!sl0!sd+1;6S1H!tu%4S1In010!s#$20000!s[1f2Q!sQ+!sN1O3O1Q1:!u7$3f0Q1>Q!uP$Q1@f1O1O1Q!uF%!uy$3Q14Q19Q1:Q!v[$Q!vV/!vF$!tx1!ua$!t/$!u\,JQ1FO4!uJ5!sM$!trA3!tr%g00AeS1K!vH$0BCS1L!v3&O1S1MQ16!tu'BQ!xj$!s/$7!s/'6!s^%C\S1NQ1JO1S1Of0O4g00E7S1P!s:$!s5$FRS1Q!sI&R!u&&!sv9Q1N!u7%L!ts$4Q1P!s/'Q!s/%S1SO3i201zpB0120Q!u6$Q1P!u1-T!u1GQ1OQ!ug%3!s\%UO4S1Vf0O4Q!tt%SO3!t21Q!t2-W!t2@V!t_&!t%&XO4!s~%!sy4N!sy-Y!u,Gf0Q1UO4Q1X!v3$!t3+!u#9f!z0$!v'GN!t}-Z!t1$S1[Q!u0>P!t&D[!s`%!x#&!si6L!tmMZ!sr%!x|3!vp7!s{Kf0!y}>!t#-g00GnS1\!v`D!tG%!uK$!sy%!s/&!wL$O4O2Q1Yg00M4!s6$6Q1Mg00NX!s4'Tg00Oc!s4'Wg00Pn!s4%S1]!wg$EO1g00RU!yJ&!~l,O!z[%!sF%T0!sF8P!sF'UL!sF8L!sF'Vg!sF8!#4_'EO!#5?+e!#4w;G!#5g/eQ1]!sQ-!{Y&!smFI!sm1i211bn0112100020101pB2121Q!wf&:f1O1O2!sI&1!sI$0!sI'!t28g01Taf0O1!t8'0!t8&21s!xo$2o").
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "#$k:p%1p%2p%3p'2g0000g001IS10g01V<S11f1f0O2g01WTg00C\S12f1O1g01X4S13!sA$YPS14g007FS15g002jS16Q!sO%Q13O3S17g01IgS18Q17O1O2Q14Q15Q!sM%2!sM+9Q18Q19O1g00[9S1:Q11f4g009SS1;Q!te$RMS1<Q16!tS$Z0S1=f4f3O2S1>O3O2!s}$!sF+[QS1?Q10!s9'Q1>O3g01;6S1@!s8$O3Q1:!tZ,4!tZ+A!s;+Q!tI$!si,=f6f5O2O3S1B!t4%nS1CO3pB1000!u9$AO1!se$0Q1Bf5!sA'O2!s-'f0!tA,3!tA+Df3Q11f5f4O2S1EQ1:g01]MS1F!sT,5!t@$]gS1GO3Q!s@5_CS1HO3S1I!sC3!t3&J!s>5CO3S1K!sp3``S1LO3O2O2O2S1M!vz&6g00BCS1Nf!w%$0fCS1Og01:1g00@@S1PO1O1S1Q!v/,:Q1M!v5$!se&E7S1R!se&=DS1SO3O1!sS-IQ1<g00ZYS1T!w:$p-0g01b<S1Uf7O1!v7$0[TS1VQ1Sg00FRS1Wf!yp&VQ!s2%g01cSS1Xg01d1S1Yf8O1Q!ty$@IS1ZQ!s%N!uI$!s$?S1[!vF%!vc'Wf!yA$SO3i201xi211ln10112000021012100!uj-Jg01eLS1\g01fgS1]!u_%!sn$!yN'Q1KQ!sG$h=S1^!sG6!tR'!|F$7!zv57f6O2S1_!|72Q!|22_O3Q!|,97!y]+`!|,>9f8!|,%a!yt&!|$-`!|$,af8!|$9F!t?2!{P3!s;$H!s;&`!sA5CO3!s82!{-+!wh,N!x~%!ze1!sp-8!t3&S1b!s>5!uy$c!s>5!|X$d!s;2!tK+!{j+Q1Rf9O!y6%!{`0b!ve$!{[+Q1Uf:O1!sA$VQ1SQ1Wf:!{L-!sB$XQ1Yf;O1Q!zB5!t2'!z8@cQ1\Q1]!ss%!sZ$!z-,d!sB$^!sB6!z%-!u{-9!vS+e!s>5!vS$f!s>5!vS$g!s;2!vS9:!vS7e!vS5;!vS2;!vS-;!vS+<!vS8:!vSGf!vS&!ss$!w[&!sE'g!vS&!sB5!}T-;!|E5;f:O2S1h!}TBh!}T<;!w++i!s;+!t55=f<!}T%jO!}T4iO!}T+jf<!}TD!t?$!}?'i!sA5!}?0!s8$!xE9<O!xE6!s^'<!t3+!xT3>O!xT1>!xT-!sB$!xT$?O!xT7=O!xTF!tQ03O3!xc&!t&$!si$!xc,!sQ0!{8$k!xu&!sT5!xu+!s['=!uY<?!uY2?!uY-?!uY+@!uY8>!uYO=!uY1!t&$!vp&!uY3=!uY&!uV&!sQ5!{K+?!z<5?f>O2S1l!{KBl!{K<?!tw&S1m!{K>Af@!{K%nO!{K4mO!{K+nf@!#B{@?!w`<A!w`2A!w`-A!w`+B!w`8@!w`O@!w`1!sx$!t=&!w`3@!uc&S1o!wc&!sT5!z92A!t+1C!sV%B!t+7AO!xf0!sQ7!xd$C!wU5CfBO2S1p!xdBp!xd<C!tu&S1q!xd>EfD!xd%rO!xd4qO!xd+rfD!xd9q!u|&E!uQ%D!u|7D!u|1F!sQ%E!sQ,f=g01iVS1s!s[,!sw$!#@U2!s;$HO3S1t!s>5!ub$u!s>5!#6Q/!s8$LO3O2S1vO2S1wO2Q1sQ1tQ1wg01j0S1xQ1uQ1vfAO3!s$$1!se'N!se%QO3f:Q!t{/FO!#7|,!s;0!tc$y!s>5!tc0F!tc-zO2Q1xQ1yQ1zfB!tN'!#8H,!sS$SO3O1f3!xS%!wG$H!vt%GO1O2g00AeS1{g006fS1|g00@eS1}Q1|!z/&J!xx3|g007`S1~!s<-O2S20g00:0S21f0!#KC$bS22!sJ-fI!z=+4!~P-Q20Q1]fJ!sZ$]kS23Q!t%&6O2S24Q10Q!t&$^JS25g011GS26g01jJS27Q1!s1$jS28Q1]fKO1O1S29O2O1fKQ29fJg003eS2:fJO1O5!t&+Q20f0Q!to0g01l?S2;g00dIS2<g00;jS2=fNf1f0O3Q1SO2Q1CO2!u?,i221pi232s1i244beg1n2001122000120123124!t71f0g01RoS2>!u5%SQO2S2?O4S2@!sd&!#4e'!s'$3!sf1Q2;fI!tW2!#5D-112100n010!s#$!tX$S2A!~~A2A!~~<J!z]'2B!~~<|Q20Q21f2O1!uc2K!xe?LO1Q23Q!xU'Q25Q26Q!xF$Q!xA%M!xA%C!xA$MQ2CfLQ2:fL!x<CQ2;Q2<Q2=fP!x,=!wr9!wKLK!wKRO3S2!#59&!#6<+2B!#3>%0Q2DfK!#6<4i251bpB0125Q1]fIO1!vg-O1S2Eg00GnS2FQ2Ef0!xT%2E!|e&!ur%!w?,!sB+L!sB'\f!~o$L!#<S$!~T$N!xN3!x#/f2!wz>f3O1!wr$O!s3&fNQ2:fN!wvMR!wvQS2G!wyNM!wyDS2H!|8BH!|8<N!|8+I!|8<!vh04!vh?5!vh&Q!s3&fPQ2:fP!vhMT!vhSJ!vhNO!vhDO3S2K!{U5I!{U,KfO!{U762HDpB1126i272EN!s2$7f1!{&5MO1Q2>!s>'f0O2!#>{$!s:-!{;$WfM!#;5$1m[!w&+f2O2O1S2LfOf2!ze+f0O6!w\+p-!w\%!sI1!wF-p-0f!#E%01O1Q12fQ!y32N!s?%N!s?'!#=;&!s<$R!s<%O2O2i281ti291z!wi38129!t800!t8%O!t84!s?$N!s?4R!s?%R!s?-!#H/&0!#=Z$M!#H2%!#=X$\0S2Ng00\PS2O!~6$1!#H;$O2O2!y=88!{%/f3!z|$Pf3fOQ2:!tD$5!vx+O!#3K-!w4,f0!vyET!vy;T!vy8T!vy'!voKR!vo;R!vo;!s?+!v`/Q2NQ2Of6!vV1S2P!vY:!#6x$S!#361!~~-f1!~UIV!#;7iS2Q!#5`AQ!#5`;SO!#5`&RQ!#5`9!uP/3!uPIX!uPjO3S2!tp$!#4H0RO!#4H'SfT!#4H6:2SLpB112:f0!u4$!u+'!zsDU!zs;U!zs8U!zsD1fU!#9Q2!va-1!va;W!#8bRT!xrBT!xr<U!xr+U!xr;!u%/3!u%;Y!u%QO3S2V!xK5UO1S2W!xN'VfV!xN5!xH+!xB&!x45V!x4;V!x48V!x4'!sr02!sr%W!sr4!s?$N!s?'!sr'!s<$R!s<%!sp&1fY!v=/3f2!v=/!wu2@!s-0O3S2X!t]0Y!wm+Y!wm,!t++[f5f4!t+/S2Z!v{5YO1S2[!v{'ZfZ!#[@@4!ux%Y!ux45!ux%Z!ux1!s<$R!s<%!vj0N!#rh$Nf[!sW1!s<$R!s<'!vO$]!uI,]f7f6!vO2!v22]!v2+\!v26_f9f8!v21]!v25\O1S2^!v2']f^!v2?!#p@%Nf]!u@19!u@%^O1O3g00_aS2_Q11f`!t\,`f:f9O3S2`!t_$S2a!tb&b!uN5`!uN+c!uN6bf<f;!uN&S2d!sm&eO1S2f!uT-S2g!uW$cO1S2h!uW'efaO3S2i!sJ'j!u]'g01niS2kf`Q2bQ1{!tD$C!s+$5Q16f0!t%&0129S2lQ2F!sH%O2S2m!tn$bO1g020;S2nQ!uT&O6!sp'NQ2aO1S2o!sx0Q!sx,p!sP-`O1S2qQ!s:-f:O1Q2pg01P6S2r!s;-1Nf_O1Q1Qf1fIO6Q2qg00IS!w6'O6Q2og01DcQ!w@&O!t2%!t|%1RS2s!t|5R!t|&t!s4$8!u#,!#kh%!u%%u!sU-!u%$vQ!s:-!u%%!s6-_!s6$fH!sB&!#F@$vg00J^!t|/tg01CK!t|/R!t|'2gS2w!t|5W!t|&x!s4$\Q1^fa!#H5$!tx'y!sQ'SQ2yg024>S2zQ1^f`O1O1Q2xg01MS!tB/W!tB'5IS2{!tB,O6Q2XQ2_Q2gQ2jQ2c!yA,2lQ2mQ2fQ2nQ!zU&O6i2;2_H!tV$;Q2hg026aS2|Q2if0!|T$2i2<1C!sG$<O4!sO%O4i2=2T!y2%=i2>2T!uA%>!$0[$n20!#T`$1!#gY$0000i2?2H0!sL$?i2@2T!wm%@!sX=!#3y%X!#A#2!#@c:2f1!#:}8S2}!#<lA}O!#<l:X!~I+~!~I,!t_HZf4f3!t_9O3S30!#5A4~O!#Ao&30fY!#5>4e!vP$:!#Wj$!s+$8!v\%i2A1d!#=['!va$12A129!sK$!#H`%0Q2P!#<{6S!#<{:!s?3!#<~'!s?,!#Lg&1O!#mp+!zo$NQ2Of7!#I&-!x<&Uf!#<G12?!#<B,31Q1:Q!#@w,!#;&$!vE,!#?a&f4!#?`6!$3z3!#D_6!sx$N!#?j3R!s?%R!s?-!uT'4!uT-4!uT+:!uT4!t0'!#<m%!#@$2!#<p'W!t045!t0-5!t0+;!t0,!v\&Yf6O2Q!vD&YQ1d!v5'!#>s%f8!#>r@N!$,B$N!#>r3R!#<#$!#>\%!tj08!tj-8!tj+>!tj2!sm'!#<X%[!sm49!sm-9!sm+?!sm'!uW&]f:!uW,\Q1k!uW'!#>@%f<!#>?@R!#}Z$R!#>?&!tO-<!tO-<!tO+B!tO+!#>P%f=!tO,!#=t+!#vd$!zF-!#=G%f?fa!t^3g027@f`f=Q!#;O%!#z-%2!#;O$3f9f[O6!sC'N!sC%!#;l'5fI!#;-,!#:3/=O1f1!sC%2E!#Z;-CO2S32Q2EQ1\f0Q!#{1&i2B1o!~a$Bf0Q1\Q32Q!#}}&eQ1]f`O1fBO6O6Q31g01Kf!}L0!#6%&<!#NO&g028Og028kS3!#xg%B!#Ox$!#80%C1!#4Q$Cg029H!~6'f0O6Q33Q2|!y@-2faO!#6X%34Q1o!#5]+3!}>$!v{$@fb!v{,!#;v$212?!#:'&i2D2T!#:1$D!#:%$!#9C10!#9C+!#9o$!#:C7!sL9@!sL=!zj&T!#8V>f1Q2?O4S35!#9q@35!#9q;T!v?+6!s;+!tA@3!tA$O3S37O!#9S236!vt'Q37fU!#9S@8f0O1i2E1s!#9K%E01!#bn$!s'$Af1O1i2F2s0!wW$F!s+$:!v5&O!#WG<!#nW2!{%-!#a{$38!#ik%38!#a]-!#hj=S39!w#B9!w#<O!w#+:!w#<!u3H4!u3%;!#h6%3;!#h2-!#g5=O3S3<!wq5:!wq,<fP!wq;6!s+$7i2G2nm!s2$G!#>#$!#fT&KO!#Qe$!#oH'3=O3!~e$=Q1WfKO1!#5L'MQ2;fL!#JL$3>!#L_4M!vH+?!vH,2;fN!sY&@O1S3A!u>-S3B!uA$?O1S3C!uD'@fNO3S3D!sJ'E!uJ'Q2kfMQ3>!#F'212Q3>O1Q2n!tl&!#Kw,!#uL$pf6Q1N!sL&s!sL4R!sL%uf5Q1R!sL&w!sL4W!sL$1!#Hk&N!#Hk/3F!#Hk+3FQ!#Hf$MO1O!#rM&f0!#H_$!t+%{!t++!#HY'3BQ3EQ3?!uT33AQ2n!vb&O!x=%;Q3CQ2|Q3Df0fJO1!tT&!#HH,!|t&M!#E[?3>!#F|,3G!|0BG!|03!xT/!t5@@!#FR0H!{21!xg,HfN!{,B!#9E&!#3n%101f0O1pB2127!s+$B!{C%!us$I!#{~9Q1}!#5k3!#9}'!#|#6IO!#|#BJ!|H%I!~9$JQ3IfIQ2:fI!#sELM!#|#{H!su3!$$LB3J!xxBJ!#6&;I!~`+K!y2;!wL?J!wL?K!wLDL!wL%L!wL$LQ3LfKQ2:fK!wLMO!wL|J!wLRO3S3M!#8C4KO1S3N!|?'MfJ!|?6g003HS3OQ12!$3F$3O2S3Pg029!$NP$|Q3PQ1}O3Q3K!t&'!x0'!sW&3!sO'O!xE-2!s[$!sX%g02:?!t0/fDO4O6!}1;=fIfHO2S3!#oLA3!#oL3!y`>=fKfJO2O3S3R!#3Z1!vA+R!vA8pB2126i2H1G!s1$Hi2I1W!s1$Ii2J3_!#W&%J!#4'$!#V|<!#D9,;!sL'1!sL:i2K2HB!s2$K!sx+1!sR;L2HA!s2$L!sR?2!sR$M1E!sQ$M!#5T$8Q1DO1Q1{!|5$!|p04!#8@-S!|h$!ww$6!vz1f0!wm@!|2%!~`86!~`+T!w~:f!ww$U!{B5TO!#@_'Uf7!w|5!uY$!#?r$E!#?a&J!tH2CO3S3V!#>x&W!v&$JO1S3X!t%%f6f6!#?d+Y!t''f3!#<s&WQ3YQ1JQ2|Q3Vf2!#}C$i2N2E'!tN$NQ3XQ2F!sq$!ta$000!#<e35!zh23S!{\BS!vn4J!{\;!x>16!#<I0!#mD1!ul'Q3Z!um,!{m-Q1=!$e;$g02:_f5f4!xg$6!yc,i2O1n!#IU2C1112O!#IK$g02<0f2Q13Q1Cf!}K$2f1O2O5ei2P1!#aj$P!s+$Ei2Q3gzh!s3$Qo").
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "#$+%p%1p%2p%3p'2g0000g001IS10g01V<S11f1f0O2g007FS12g002jS13g00C\S14f1O1g01]gS15O3g02=8f2O1g00[9S16Q12Q!sS$3eS17f3!s@$=DS18O3Q16g00[TS19g00fCS1:g01:1S1;Q1;g01@IS1<g00@@S1=O1!s$%S1>g005AS1?f3O1O2g01KJS1@Q!s7%g02>?Q1:Q1;Q!s\%S1A!s6'!s%/!sx+O1S1BO1O2S1CO2!ua%`S1DQ!uz$RMS1EQ13O1p-0g02>\S1Ff5f4O2Q!s?$p-0f0!u^%Q14!us%2@@S1GO3S1Hg01]MS1I!sH,1O1Q!sC%JQ!v@'Q!vh+_CS1KO3S1L!sC$1f7f!u[$2A\S1Mf1O1O2O2O2i201oi211zn10112000021012100i221xi231an200112200012012312!t|-7f5O1Q!wR&Q19Q1>Q1?f6O1O2Q!vp%6O1Q!v5%!sI07!sI-7!sI&Q!vQ$Q!vL,Q1Ff9f8!vG2HQ1IQ!uq&!uZ';f!su$!uU-!uK5!uA;!ta'9!ta-:!ta&g01WTg00E7S1Nf;!uc%2g01YPS1O!u}'!s@+3S1Pg01IgS1QQ1P!sw%!sM-<!sM+RQ1QQ1RO1!uk8>f=!ukF@!uk^!t`'=!t`+Sg00AeS1T!t`1O2S1Ug02BbS1Vf>O1Q1U!u&4f0!t{DB!t{Zi241ppB0124S1Wg02DB!tT%!{_%D!s%5g02EkS1X!ta$X!wJ%!s0A3!s'/S1Yg02G8S1Zg009SS1[!uc-Q!u{%O3S1\O1Q1Z!s4%!};+Q!s=%GO3!{W&2Q1YQ1ZQ!sl4?!sl%]!sl%?!sl2]!sl&!y56Vf@O1!w6DC!y3a!u&9AO1O!s1$Z!s1%!u#-!sQ3B!sQ'!u;$VfC!yP6!se:f0!s`-!z$3!upEI!z$\51SpB1125f0!tt0E!tt$!tz8g00=bS1^!u5/2f0O4!u9-!t~'!uf,f4!sC+!#7~,!sX,6!s;2K!s;&1fKf!yo$M!#:Y$!uS9!u:,!wg=!u#03g01RoQ13f0O2!u1-f0!}/$5i262rc!s2$6f0!w~<!s|21g01;6S1_!s5$!s}-g01j0S1`!x,$!ua-2!ua1Jf2!ua%2!ua%f0O3!t^%!ui7012!s+%3!#?V$i271d!xU&4!xU$1127120f1O1pB2124!uS'82_H!s2$8!sa%!s\$0!s#$!t'$0000i292H0!s^$9Q1Ff?f>O2S1ag02HIf?f>!zs$6i2:2Z!tV%:!vH%QQ1SO1Q1T!{d$!v?/g01l?S1bg00dIS1cg02J2S1df?g02KIS1eg02LaS1ff>g02N;S1gg02OWS1hf>O1g02Q0S1iO2O2g02RIS1j!tf%!#<\$8O2Q1KO2S1kQ!wK+Q1Wg01iV!x1-kO1S1l!z83l!wQ/?Q1k!wR$!sT$!wS$=!s>$f>!#5=%!{,-?O1Q15!{B2?!xJ&S1m!s>3g01X4S1nO3S1o!sC6[nS1pO3S1q!s@3``S1rO3!ug%S1sO2!sH%g00BCS1t!#6#$AO3pB1000!tw$s!wY$!sn%N!sG%8O3O1!sI-mQ1Eg00ZYS1u!#3~&g01b<S1vfAO!#9r$9Q18g00FRS1wfA!#9>$9Q!s2%g01cSS1xg01d1S1yfBO1Q1:Q1<!s%O!#E6,!s$9S1z!xZ'!uF%w!uF+i2;1l!|5%2!|5';!~x$!u['og01eLS1{g01fgS1|!uP%!si$O2!sO'qQ!sG$h=S1}!sG6!tM'!}{,Q1bQ1cQ1dfAQ1eQ1ff@Q1gQ1h!ti%!zk$Q1jfAf@!zf5~!~_1AQ1~!z4&~!~a'!y60A!z$7A!sk+!s;3n!s;7p!#:d,!s8%!yh+!vw,t!x0%!y`1!sp-B!{D'20!s>5nO3S21!s>5pO3S22!s;2!tK+!ze0CO!ze52!#3O$!z`+Q1vfDO!z[,Q1wfD!zV-!sB$xQ1yfEO1Q!yQ5!t2'!yL?21Q1{Q1|!ss%!sZ$!yB+22!sB$}!sB6!t9%f1Q1`!ue,!t>$!x'3CO!x'6CO!x'6CO!x'3C!v^0fAO!#?H,t!sD%AO3g02SdfEfD!v7$g02UGS23!sK$j!s=%O2Q1>O2g00lNg01jJS24!sF&FfEO2S25O2S26O1!~d+\0S27Q2!#Lf%3g012RS28g00mSS29O1Q1uQ29!~x$3PS2:Q13f1O2S2;g014LS2<!#8a&4jS2=g015NS2>!s;'69S2?g016XS2@Q2@g0178S2Ag017XS2BQ!sQ&Q2?Q!sG$Q!sB$8<S2C!t^%<<S2D!u<$8O2S2Eg01<_S2Fg018gS2G!sA$=O2S2HO4g01:VS2IO7S2JQ1_Q2@O1Q2JO8g01=j!t<,AO2S2Kg01>Lf0f2g00GnS2Lg006fS2Mg00@eS2N!y}%2Mg01?>f0f2O2Q2NO3dg01?j!td%f1O3O4S2Oi2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?!sr$9Q18f0O2S2P!s3&!w1$Q!zK%pB112?f0Q27Q!xG+HfGO2S2RO2O1f1O2i2@7__arith!t5$@i2A4cstr!s4$A!|p&!yN%25O2O2S2SeQ2Sg00_aS2T!zU+!#5g+G!#5g%F!#5g%FO!#5g$S2UO2S2VQ1jfGfFO2S2WO2S2XO2S2Y!ww&Z!#5y$2[O1S2\!#5|-GQ2[O2S2]Q1MQ!sF%^O2Q1T!tN$K!s+$2Q13f0!s\$!vF$1Q2L!sE%O2Q2\g020;Q!t2&O6S2_Q2TQ2]Q2^g02VZ!t2$Q2_!s{'tQ2ZO1S2`!t'0A!t''S2a!sP-YO1S2bQ!s:0XO1S2c!s:1VO1S2d!s:/!v@$2af2Q2dg02WjfFQ2UO2O6Q2cg02Y=Q2WQ2V!s8%bg02ZJfGQ2X!s7%`g01DcQ!va&O6!t4$[O1g021R!ud,!t='N!uK&e!s4$Q!uN,8O3S2fO1!uS'g!sX-!uS$hQ!s:0!uS$i!s:1!uS$j!s:/!uS%gf8Q2jg02[U!uS-ig02\j!uS/hg02^7!uS-eg01CK!uS/N!uS'2g!uS5w!uS&k!s4$!#9,2H!#9,$2QQ19f!#8t&I!#8t-2f!#8e6!v-%l!t3'8Q2lQ1vfGO1!t2-!s30!tJ1f0!#:L,!{M$m!s4'!tQ$J!tQ&S2nO2S2o!#:M+8!#:I9f0!t,'g02_B!sk&!uU&oQ1@Q2n!#`Z6!s%5B!#BT;2pO2O2!vY$3Q28Q!#8--Q2;Q!#7r%Q2=!#7=9;XS2q!sB7Q2Jg01=F!sB7f3O6O7!#73+!sg:!#8Y7Q2C!tz$EQ2FQ2EO4Q2IO7Q2JO7O8Q2KQ2O!#6l$!#6`$!#6W$!#6O$i2B4__p!{c%B!uk&16Q2P!#Sl$6Q2mQ2Q!#>$&!#6[$!s+$Bf0Q1@!x8&L!x8+rQ2pO2Q2rf1O3!#6Z$!#Ml$!t0$;f0O!#4K'8!#R;01!z4&2120Q2kg01MS!{g/w!{g'5I!{g,!{i,?!{i&s!u8&!z8,7!#7J+H!#7J%G!#7J%G!#7J%O2S2tQ2RO2S2uO2S2v!zo&w!t6%1S2x!#BH$2xf0!#?&$@f0Q1CO2S2yO2!#6u%!tZ&7!tZ&z!tZ,2PQ19f0!tv$wO1S2{!sl&Q2{!#do%!sj1?!#4+%|!uF6!sh%}!t`&}!t`&!tV8!sj$~!tV9vO1S3!uD'Q30!tV;XO1S31!tV7!sh$!sf$9Q32!tV?!sj$3!tV9uO1S34!tV+4!tV0S35!sm%g00efS36!su$VO1S37!#=8&W!sb$!sO'!sz$!sG$8!u&3!sd&tO1!sa'RO2S39O2S3:!u=&:!u=4S3;!t$+fFO1Q!s6,7!#=}$!t43f0Q!s{%<!s{&<Q1?fG!#LT$!#hR%!z:$!w70!v=%3g00m3S3=Q29g00n?S3>g00nkS3?!#Cs$0^S3@!s1%1GS3AQ!s%-g00`<S3BO1O1S3C!s,%!#JF$!se&0o!vl%10=!s6%?b!#QC$2Q!s|$!sn$!#oV$3EO3!s;'BO2S3FO3O!tE$fS3GO2Q!ts$Q3>!t&%!sQ'D!t;'!s7'C!s7,EQ!sk%O3Q!sh$!#6_%!s7$!#Gk,2!wc$:Q13f!#Jy$!s2%3O2O4!#7$A!#5{G!#G7$!#rD%2S3H!#63&!#7#'!t&V3H!t&$!#HV$>O2S3I!s}g!t{&<!t{+Jg01Nlg02`O!sF$!t?%AO2g02a2!#:z$3!tH&S3K!uJaIQ2FQ3J!u?hHg019J!#:A,!#;5B!#;LZg01OS!tA%Q3HO3S3L!#;\'!ud@L!ud0O7Q3KO7O8!s$'!#<;BC4__x!~-%Ci2D4__x!#G[$!wi%!#3y$QQ19f!#Q;$Q1@f!#5E$Q19Q1>f5!#A:&f4Q!#vv'!#3^,5f6O2S3M!#3]%Mf7!#:'&7!#3S'!#=?%!s+;!#=W&C!s+$Df0!#4;&39Q17fGO1f1f2f<f=fAO8!#=Y$Q37g02aP!#FC+38g02bf!s7-1g02dE!#FT,33g02eS!#Ff-~g02f_!#Ff,|g02gi!s7-zg02i5!#>6,2sg02jN!#>H-7!#>H&l0!#G1-?!s='mH!s=-2^eO4O4i2E2L!#?D$Ei2F3L12!s3$Fi2G1W!s1$G!wp$8i2H2HA!s2$H!#gW'1100001!#gW+!#@c$O3Q1ag02ni!#gJ+!s`$:f0O1i2I1si2J1ei2K1n!#h|%I!#@|&J1112Ki2L2s!su%Li2M2B!yU%Mi2N2B!#Bv$N!#i-<!sF$9i2O2P!s2%O!sREP1!u`%Pi2Q1!#j8$Q!s+$Ii2R3gzh!s3$Ro").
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "#%9$p%1p%2p%3p%4p%5p'2g001IS10g002jS11g030Kf1O1g00[9S12Q12g00[TS13g00=DS14g031QS15f2O1O2Q13Q!s2%g00fCS16g01:1S17Q!s%'g00@@S18O1O1S19O1S1:O1S1;O1S1<O2O2Q1!sn%4g003eS1=!t&'2g01KJS1>g00efS1?Q!sB%Q16!t&$!sz&@O2g02>?Q1@!s@'!t'$AO1S1BO2S1C!t3032nS1Dg02OWS1E!t;$1!sG,6!u,'1@IS1F!t4&!t8%Gg005AS1H!tp'>Q!s2%Q1CO2!s$'g034LS1Ip-0g035hS1Jf3f!s?$07FS1Kg007`S1LQ!s%&1Q11O2S1M!s-&N!s-&Og008@S1Pf1O1Q1Pf5O1O3!tw$KQ1OQ1Pf0!s?%4O1O3S1Qg02=8S1Rf0!uI+Q!sS$1g00C\S1Sf0O1g037CS1TO3S1UO2i201xi211ai222rcn011200003201211221!s-$0121f0!vg+Q15!tF$!xs'4O1Q!x?2Q1=!u&$!s8%>Q!x0%5O1Q1@O2Q!w^0Q1DQ1E!sU$!wT-GQ1H!si'>!s2&!w30!t:06!t:46!t:?6!t:66!t:-6!t:0Q!x@$Q1Jf7f6O!wJ-!wc&9!wc;8!wc%VQ!w^0VQ1UO2!w2C!uP'8!uP49!uP?9!uP69!uP-9!uP2!s~-:!s~?:!s~6:!s~-:!s~-!vN,;f:!vN6=!vN;<!vN%W!vN1W!vNH!u<'<!u<?=!u<6=!u<-=!u<0!sb1>!sb6>!sb->!sb+!uv,?f>!uv6A!uv;@!uv%X!uv1X!yFN!tx$@!tx6A!tx-A!tx-0!tS4C!tS%YQ1R!#8`$38aS1Zg003HS1[Q1S!#5N$TO2S1\g00:0S1]Q1[g039?S1^Q!#6Y&Q14O2O1O2S1_g006fS1`Q1`!v='`Q1If0Q1L!tT$1Q1Ig03:\S1af4g03<3S1bO2S1cg03=JS1df1f0O2S1ei232s0n20!v2'120123122!s|%Q!tu%4!tu+fg03>fS1gf4!uH$@BS1hf4O1n010!s#$!sm$!s41!w~4I!v8%i!x%7H!sB%j!x%+S1k!sN$j!x+$S1l!x/Ag03A^S1mf3Q1b!yJ-g009SS1n!vB'a!sG&S1oO3!tI%3!ye%c!vh+O2S1p!vv-!sq&Q!sl'f0O3O1S1qQ1Pf6!sd%!wY%!wQ,f1Q1e!w$9!v42L!up%r!v47K!sB%s!v4-t!sN$s!v4&u!v4?i241EpB1124f0!uC;g00=bS1v!uQ&1f0O4!uU%wQ!#7B&g01P6!th&!zz$P!#4^$PfMO1f0f9O6!u1,2!s@+O3epB0124i251r!s1$5i261!s<%6!zM%i271pi281di291z!vQ&70!u=%28129f1O1pB2127!s+$4!w45Q1o!w5K!z#&x!w57G!sB%y!w5-z!sN$y!w5&{!w5?eg01@nS1|Q1Sf3!|J&g01APS1}!t:$1!s@-3!|s&!sO'S1~O2Q1f!}8$!sU-5!sU+!~T-1Q1gf7O1Q1hf7!}<3Q1rQ1tQ!y2Af1!t1,6!t1&S20g00_aS2!y>,!t4%PfJ!v9$!vn&!s\$7!s\+3f6f0O4Q12Q22Q23O2ei2:2FS!xV$:!#Ao$1IgS24Q20O1Q21Q22Q1Rf7O1f6f5!sb+!s9%O2e!s`,i2;1bi2<1nn10212;1250102111261012<!y'$;!s+$5!vD/Q1~Q1g!w#%hf3!vE5xQ1zQ!xBB!sC$;0102010!zD%;i2=1F!tp$=i2>1K!s1$>!s+$!|u%!#8J&!t\1_!zp1af2!#4Y%e!#70>\Q1g!|b%hf2!#6oQG!#;o:F!x<%5!#;o/25!#;oCpB1000!s++!uf$|Q1=g00>BS26fCfBO2S27O1S28Q14O2!{3,!s7%!{^$!sB&S29O2!{n$=Q26fDfCO!u`$!s]$!{m/!sE$EfD!sE'!#6o/g01RMS2:Q1!w9%!sa$!w0$!s:&O2S2;Q1]!v5%`Q2;!tB$DQ1Eg00:NS2<Q26fGfFO2S2=O1S2>O1O1S2?!tu&@Q!#5w$!t3'26Q2>g00?bS2A!#LW$2g01RoS2BQ11g01SQO2S2CO4!s`3>g01;6S2D!ti%4!x11S2E!tp'Z!s%$[Q1^Q1EQ2=!#>P'g03C<S2Fg03CYS2GfFO1Q2Gg03DjS2H!xd$1!#@+$]Q1[fFg03FIS2I!#?3%2J!zG,2;Q1aQ2=!zH&!ty/f1Q!uC$f0O2O4S2Ki2?1s!zi3?!zi$!uY1=Q!uT<L!s701!sZ%!#@V%df2f0O!{_+!us%S!w{%TO2S2M!uG%!v0%f1!#AY/!|j31!|j;?!|j,2MQ1g!t-%hf1!|jAn101125000!{u$200S2N!t&65Q1iQ1kQ!#@>A1!{@0FfE!{@+S2OQ2JQ!#Cp/!{3/!{G&2;!#D%-!x5&6fIfHO2S2P!#@r$2QQ2K!wxGP!wx;Q!u[;!#3p1K!#3p:!#9-%R!#3p0R!#HaGmQ26fHfGO2S2S!#C]0Q!#CX,Q!sC&S2T!#CY%Q2S!t^$2QQ!#CO5q!sH$6fKfJO2S2U!#CG3!w0/!w$,f1!vk;!vBJN!vB;M!vB%!#RE02V!#74F!#Ca5w!uU&NfMO2S2WO1O3f!#8j,!#B~%O!#B~,!#By$!#Bt-!#Be/0!#BeE!vR9Q2T!vSb!yV&X!vV7!#Jn$2Y!#C5+2Z!vY$Y!#C5$2[!#=q?f5Q2Sg00GnS2\!t$&H!wE$2!}U/S!}O&Q!#Ou,!s<$S2]O2Q1>Q2]!#Ou%f1g00AeS2^!sc$HfHO1!s0$!s`&!#55$>f0!sV&S2_!w;$9S2`!#9,$2RS2ag00mSS2bO1g00ZYS2cQ!s3%13PS2dQ11f!uc$eg014LS2f!wA$g014jS2gg015NS2h!s;'69S2ig016XS2jQ2jg0178S2kg01;XS2lQ!sQ&Q2iQ!sG$Q!sB$7XS2m!sB:8<S2n!u#%<<S2o!uZ$GO2g01<_g018gS2p!s;$8O2S2qO4g01:VS2rO7Q!s|9Q!sw$Q2qg01NlS2sg02`O!s9$!t,%@O2S2tg02a2Q1A!xh%uO4Q2rO7O7S2vQ2DQ2jO1Q2vO8g01=j!t6,kO2S2wg01>Lf0f2Q2\Q1`g00@eS2x!#3]%`g01?>f0f2O2Q2xO3dg01?j!tK$4f1O3O4S2yi2@4__ff!{i$@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!xU$CS2z!uH$_!y$,!#VT$f!#VO&!#B9,CS2{f0Q1HfIO1f7O2i2D7__arith!t'$DQ2]g03G]S2|!#5}$O6O4!#JH0!#<5'!{-&TO2S2}!#<6-!#6&$!#<792T!#<0A}Q1g!t%&h!s-$!#Ev?2XQ2ZQ!}MB!#H@6!#3q:2LQ!#<t]e!#<N?Q1]Q2xO1Q2EQ!#@F4!tD^i2E2P0!y$$Ef0O1Q24Q2OO1Q1|Q!#EH%!#G[,!s7$3Q2@!#GP%D!wz$<!w}&O!#GT6!sI+P!sI,3!#?2@1!#F_5<Q2UO1S2~Q!#Fb'S30Q!#FS6~!#>~b!#;I$31!#856!#Xo$32!#85+33Q12Q32!#85$34!#BIH!v5+6fJf!#G3$!v;'S35Q2^!#X\$BCS36Q2~O1S37!#<F,vQ1N!s5$vQ1M!s/'!#8,$S!vN'6fLfKO2S38O1S39!vW/:O1S3;f0O4g00E7S3<Q3:O1!s5$FRS3=!s5$S3>!v|&!t:<fLO1Q36!v5$4Q3<!s/'=!s/%S3?O3!#9L$!uI%Q3<!uD&@!uDH3;Q36Q39O1S3AO4S3Bf0O4Q!tg$!t&5=!t&&C!t&?3BQ3<!sy&DO4!sv%!sq31S!sq&E!tuGf0Q3AO4Q3D!ur$!t'$!to;UO1S3F!usH1S!tu&G!t,$S3HQ!u$=3!|0&3I!us@H!sd%=Q!y+%J!sq86!sq&K!tuH3G!sz%<!sz&LO4Q!t#91S!t#&MQ!vtJ6!sz$O4Q!s|>36fK!#@i%!vpG!tr$N!u%%!s{><!s{L3N!{h+S3O!t#%!sz9=!szC3O!|R+!zV;!teK!v\$!}N;!t#0\!vSD!tB$!w,%!st%!s/&!uF$O4O2Q3Mg00RUS3P!#L8$O6Q3Fg00T0S3Q!s9,Ig00ULS3R!s9,Kg00VgS3S!s9,Eg00M4S3T!yD$O6Q37g00NX!s5+@g00Oc!s5+Cg00Pn!s5&S3U!xU$0O1Q3PQ!#9#-O6!{_$!s@$Q!s@4<!s@&R!s@46!s@&S!s@3!#8k&!sF%!#jA'3VeQ3Vei2F2A!#<I$F!#<I&35O1f8Q2~Q3U!se,2~!se-eg03IB!uD$!#Bx&4Q15!|H&WO!s9$3W!#};'!#yR%!|7%!#u</Q26fMfLO2S3X!#sL&!#vX%Q2WO1S3Y!#v\+g03J]S3Z!sa,OfNO2S3[O1O1S3\!s_&3[O1S3]g03K:S3^Q15!s9&_O!#[-%!#;~'!#Ky$<Q26fPfOO2S3`O1S3aO1g03LLS3b!sz'!s>$cQ!su&`!t{%S3df0O2!#Q]+!#;}&3aO1S3eO1Q3b!s9'!sh$fO1S3g!s[4^Q!sS$1^Q3f!#RU-!~n%aO!s-%`!sA0g03LiS3h!sF%3h!sF/!wX'!tV%i!vu%3iQ16Q1:O1S3j!#}%&!s$%pB212<!#c51!s++g01KfS3k!~^$G!v]'!t2+XO1S3l!xd&l!xd&S3m!sI&3YO2S3n!s4'\O2S3o!xU&3c!xM,S3pQ!xK/QfPO2S3qO1S3rO1S3s!wR'!s9$t!wR'q!wR'uO2S3v!xL9RfQO2S3wO1S3x!w]&!ss%!s9$y!ss'w!ss'z!wj%S3{!xJ4xO1S3|!xJ0!sk$}O1S3~!s^&40!xM1|!xM&}!}6$4!tr,f5!xJ$wO1S4!y'03h!t9%43!s1$w!xK5!sD$4!xK%44Q!xC%S45!xFK!#6]$f0Q3NQ3T!}U%6!t118O1S46!xJ%46!~05X!~05W!~#03]!$%U,3ZQ3gQ3d!}:8!xE$47!vv%3u!|g947O1S48!sK&s!|W6!sC$1^Q3r!|W5!t0$9Q49!w-2!tD%h!yb%!w'1!t?%:!w'&:Q!|HQQ!|C&h!vH$!|H32WO1S4;!v|&;!|H'4<!|:']O2S4=!s4'gO2S4>!vv't!|H-4?!vy$~Q3zO2S4@!{j9SfRO2S4AO1S4BO1S4C!{m,!s<%D!{m&4A!{m&4E!{5'F!wP4!si$GO1S4H!{p,!sn%IO1S4J!sa'K!wf1!sY$L!s1$!#]$$4M!wl0!si%NQ4N!wl3!t@$Of5!wi3!s>$P!wi&P!{n+Q!{nUhfMO1g03NG!#:5$O6Q3mQ3nQ3oQ3pQ!#3d'!~t%!~B%!~&-Q42Q!}{1!}s$fR!ym$!}OM!yM&1S!y9$!yM03_!#6g%_!}C13cO2S4R!s4'sO2S4S!yB'y!yB/TQ3ZQ4JQ4EO!#;Q9TfSO2S4UO1S4VO1S4W!y?-!s<$X!y?'U!y?%!}c:!sc$Y!#6$-!se%ZO1S4[!y6'\!y61Y!}v%4Z!y3%]!sD+f5!xi+!y%+V!}o$fT!}n5!tJ$^!y'&^!}n+S4_!y'R1SfNO1Q3P!#gI$O6Q4<Q4=Q4>Q4?Q!|{+!|0%!{S%!{81fSO!s,'!y10OQ3h!s;&!zj%S4`!y4N3_!y//!#dZ$3f0!y,2tO2S4a!s4'~!#7>'4D!y&/b!y&$[!s?$XQ3^!$Af$!y6;UfTO2S4cO1S4dO1S4e!y6-!s<$fQ3^!$AD$!y0:!s]$gO1S4h!y3-!sb$iO1!#7}6!sS$j!s1$i!#8$2fUO!s,'!y73d!y7%U!y75!tQ$k!y7&k!#8#,S4l!y7Q5fOO1g03Oe!#Eh$!#<30fO!#;j'!s2$!wg'4RQ4SQ!}E+!wZ%!|e$!y'$1S4m!wI4!}@+!}8'!{`$1O2S4n!vS,!|`%!|H-Q1SfTO!s,'O3Q!{kKQ3kg03QBS4oQ3fQ4o!uO0Q!uO-Q!uO+S4p!z,'y!zF+1D!$KP,!u5$!#>T/1D!$;D$?Q!yQ$Q15!wx$1S4qO2S4r!zH;VfUO2S4sO1S4tO1S4u!zH-sO1!sr&V!sr%v!zM<!sb$wO1S4x!zM%f5!zD9!sJ$yQ1^!$LQ0!vy$VO!s,'!zC3t!zC%V!zC5!tG$z!zC&z!zC0{!wgGi2G1c!zH$Gf0Q1EfP!zH$R[!#L>$!zH2P!ww-P!zH-!~~'!v+$fR!vL%|O2Q!~w%!s=%!z$$S4}Q4n!zT3!~^$4r!vO3!~:-!x='~!sJ4j!$$-%!#9@$3Q!}3I!#5Z&tQ1!#B2/!u3$!uY'R!uY,!#5z$!#F&+4}!zJ'f3!zI3Q1E!yH&50Q1?f4Q4vO!#5c;WfVO2O1S51!#Ju&f5!z5&W!sk%2!z5;5!sE$3O1S54!vH,!s\&5!z=653!#;b$!sL'!z?2WO!s,'!z?2!tj%h!s@-!z?'!tQ%6!v'%56!#F]/S57O!#5\M=fQ!z:$T4!#Ny$O6Q!~h+1=!w_-!y~'!#5<$58!~t+1=!#4T$!wU/4~!s@&UO1Q!~l$59O2S5:!z@1!~V,!}=$4vO2S5;!z'4!~<$50!s>4y!vt&V!zC'{O2S5<!uuEf0fMfIfAQ11Q2aQ2bO1Q!#yv%Q2eQ!#yb%Q2g!#wk8!#x&=g01OSS5=!t$$qQ2tO3Q2sQ!#wk'S5>!#wi'5>O8Q2wQ2y!t|$@!s+$A!s+$B!wg$!#h=$!{U$0!$P}-!s8$!w8-!uQ+12C!xB%SO1fF!u|&DO4!wY$|!w0&R!#6_'R!#9|$!~v3!#K#+fSO1Q4mO2S5?!wD4H!w\$8!s>4L!w\&S!w\'`O2S5@!w\,!t935?Q3ZQ58Q5?O2S5A!t69Q!s?&5!ul$RQ4VO1!$'x%!#4z&59Q5:!yR9!t0$0Q5;!|3$3Q5<O2!sL,!~#%55!sL$5!ur&WO1Q5!|e'3Q57Q1R!#3D%XfW!#ph$!tO+!#SL%!sD$YfX!#q-'!~~+Y!|E%B!t1$B!t1&Y!wQ+Y!wQ'!#3D3!s}+ZfY!#4a$C!t$$!w'%Z!#3W5ZO!s,'!#3W2C!#3W$Z!#3W4CO1S5D!#3W%D!#3W/!$+W0!tY$[fZO2S5EO1S5FO!$+h55FO1S5G!sv&G!#~6%g03UP!v-&!#a4$5H!v$&[!v$+!s?$O2S5IO2S5Jg01]MS5!#QD$>Q5HQ5IO!uJ+Z!s7'S5LQ5HO3!xD&3Q5IQ5H!sO+5LQ5IO3!#5v$M!#9#+\!vi%!tQ$\!tQ+\!wS'S5N!#`A$V2Q1@Q1B!}4&4!$'0$5O!v`'!s?-!}F+S5P!#;<%!sK&!sY$Qg028OS5Rg03VZ!s|%f1O3pB0000i2H2Ha!~[$HQ5QQ5!#P%&!~E2Hf1Q2\g03W>g03Wd!t-'O2Q5OeO1Q5Pp-0p-!$$q$!s%0g00m3S5SQ2bg00n?S5Tg00nkS5U!#4n$0^S5V!s1%1GS5WQ!s%'g00`<S5X!x$%YO1S5Z!wq%[Q!sc&0oTS5\!sn&!#5[$!#xk'5]Q!s~$Q5YO2S5^O3!s6'XO2S5_O3O3g011fS5`O2S5aQ!ts$Q5T!t+%Q!t#$Q5]Q5[O3S5b!s='^Q!sc%Q!s^%c!s^'!s/+!sp5[!sy4!tX%!{=$d!th,WQ!ue$2S5e!t0-f!sv'f!t#4!tc+dQ!sY0g!sP'g!#9g&O3!s$1Q!$4o,2S5h!sl$!s+-!$5%$5O2f3g013nS5i!$#s%f6Q!s2,!s[76O2!sJ02!s>&4O2O4O4!#;6Ag03XE!#;88!$5m:=FS5j!sB7f8O6!$52A!$5i$FQ19!w?%kg019JS5l!sA'9O2S5m!$5''!tT:Q!tO:9!tOC5kQ5lQ!#=X%!t[+!#oj$!s6&:O2O3S5n!tR+O7!$6V+!#>rT!t5-!$rn'2S5oQ5lg03XiS5!sF$5mQ5kO3!tC&!t?aq!uZ$!s}%n!s}Ng03YL!t>U!uB$!$:B&4O2S5q!vZ'6!t@,!u$F!s]+8!s$%!#Au@i2I4__x2!s4$Ii2J4__x!#z=$Ji2K4__x!$C\$Ki2L4__x!$Cd$Li2M4__x6!s4$Mi2N4__p!$:<$Ni2O4__p!sz%O!#6c:Q5KQ12f!#wp$1f5f2!#:9%f7!s9'Q1?f!}9%3!#Ba$!s=$4Q3bf3f6!#>E$!s9$2!#Kf%!s<$f7!s@-6Q14O3g028k!#9`&!sk&14O3!#Ir<112C!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$Of!#:_$?Q1=fa!#;j'a!#8T$rO2S5s!#<<%!s:&t!#>5%tQ5sO2f4Q5r!#AV/af`!#@W$uO1O1Q5t!t$'1=Q5uO1f5f7f;fFO!$]K$Di2P6__sat5!s6$Pi2Q!s6%4!s6$Q!s<'R2z3!s2$Ri2S2H!s2%S!$$o&HQ!#@>$vQ2`!s:+f[O1Q2`Q5JQ5MQ5N!z%$zQ!$?:&^O1fL!#Gm&!t%%!s{&5vQ2|!#A>$O6Q5Gg03Z0!t0$O6O4i2T2_H!y9$Ti2U2F!yE%U!$JU'11!$8M$12!s/&i2V1!sW%Vi2W2F!z+%W!sW?X2FC!t\$X!s+MO!$A-63E!$A%$5w!$A%0~!#AS$!$V:8Q2~!$V;E5wQ1g!$#m%h!s-$!$A1?31Q33Q!$:I@!$NL$Ff0O1!$cr61!$cr9!$AK3E!$AK~]g00AEO!$AMt!us$E!usc!$CA+9O!$`{2!}[$7O1S5x!xn+Q1!$A-25x!#C`+!$@{65x!$@{;!$`H87!t;,2FQ2GfBO1Q2GQ2HfC!#H]&!$`9%BQ!$`4&!$Zz37!zR%!$ZnH7!tq;!wvJ!$B|1EO1O3S5y!#N1&!$B|-D!sB%z!$B|+5{Q12Q5z!$B|$5|!z+HJ!$ga$Q5yQ5{Q!s[Bi2Y4TAIL!xy$Yi2Z2Hz!yU$Zi2[2Ho!s2$[!$Wp,!uU$!#3h+!#4<&\2Hw!s2$\!sRE]2Hp!s2$]!#4h1!sR6^2Hb!s2$^!sRE_5flush!s5$!$Ud$?o").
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpU ()) [] "##Bsp%1p'2g001IS10g002jS11Q11g00:0S12g003HS13g03[<S14f2O1f1O2O1S15g006fS16Q16g007FS17g007`S18Q!s%&1Q11O2S19!s-&:!s-&;g008@S1<g03\VS1=Q16Q10f0!s\$:!s_$0g03^4S1>f3O1!s>$9!s>%f1!t&+!s4$g03_VS1?g03a<S1@g03b\S1Ag03d<S1Bg03e`S1C!t2%g038aS1DQ13Q14f:O1g00=DS1EO2Q12Q!uc$g;S1Ff:O1Q1EO2O1O2g03hWS1G!sk%!sc$F!sc&fCS1Hg00@@S1I!sR&j4S1J!sF%3kMS1Kf:O1n010!s#$20000!t%$f:!s;1f9O2f0O2f1O2f2O2f4O2i202p0i214goodi224lazyn20011!s[$120121122i231pi244nice!sG&3!sG'0124i251xi265chain!sH&5!sH$1123126f4!t_-100f2O2O1Q1<f4O1O3f0!uw'!v_'3!vC&!vZ%Q1F!s8+O1O2Q!vP2!sB$HQ!vF%Q1J!s7%Kf3!v<93!s;3!tG-4!tG44!tG06!s%$7Q1;Q1<!yv,!t^16!t^3!s7$Kf6!t^96!s;1!v7%6!v7'!sx$5!sx1!tT2G!tW,Jf7!t:%7!t:8!t&%7!t&%g03lff6!ye$nDf6O1i271bn01127!s]'pB2127g00GnS1L!t@%f5O1O2!sN7!tc+f0!xN-Q1>!ve%;!}@-!u4+=!}U/!}c&!}K:Q1?Q1@Q1AQ1BQ1Cf9f<!{@5!{&7!zu7!zg00!zg&5!vB2!tg$!t_+!u,5!twJ;f>!tw]f9!tc';O1O3i281zpB1128f0!tP$!tH+!tq8!tc'2!tc3=f@!tc-3!tg%!tc7f=!tO'?O1O3!tJ%!tP,!tJ,f=i291cpB0129i2:1n!s1$:i2;1l!s1$;i2<1g!s1$<f1f0O!uh48!t&$0123!sF6!#3V$!sFF2123i2=1T!s1$=i2>1t!s1$>!z8;Q1>f!u\$!xDL!#4c29!#3B39O!#4c<9!#3'2!s7$Kf9!#3'89!#7y18!{_j!#7H&1!xQ'3O1O3eQ!~J+3!tn%!vS,f3!sS3!~h&1!#8'$!~h2Q!#<v&Q15!w631!w6`8!w648!w6>8!w63!s7$Kf8!w698!w627!w6r2!#;X10!vq'2!wF&!v]&g03obf2!{R$3!sH/i2?8strategy!{v$?i2@5leve!|x%@i2A1s!s1$Ao").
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
