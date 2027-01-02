(*                   (zlib 1.4; the HZ restatement, STAGE 1, row 3): the TWIN of                  for the new pair
   ZdHzNewU.HZ14: a copy of that text with the tuple [hproj] extended by ds_insert (the sharp bound reads it) and
   named [hproj14]; the proofs are the same sentences. ZdHzFrontU itself is not edited. NEW (one list row).
   The text copied: *)
(*         (S6.4 part 2, piece (b),           ): the front and the tail of a deflate() call keep what HZ reads and the
   input count. ZdDeqDeflateU's window-field frames (proofs as there) with [hproj14] for [wproj]: prev, head, w_size,
   hash_size, level, strstart, matches and cs_avail_in. The front's strm writes (adler, msg, the pending flush) keep
   the input count. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  RefDeflateEnd1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqSend DeflateDeqCore DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeqU ZdDeqEarlyU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdHzFront14U () := KReplay.lz_vm "##`~I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!sF<6option!sH/7Numbers7BinNums1Z00C!uTe9!uT&Lz=flush_pending!t%f>Ref!t+&Hdr3<zlib_s3_spec!v8=bool!vv4!sF-negbC56Stdlib6ZArith6BinInt1Z3eqbC!xar:ds!v3'K!wT?1K!x\A1!tgs>set_last_!x$$!tk@3!sD=8positive!sK/!zN:!u:g6ZIface4Z_OK!t?D2I!|o72eq!{ch!tY&3arr!stV2DU2Zd<ZdHzFront14U7hproj14!z}<3fst!z_tset_status!t%s8!t%%rm!t#s;ds_strstart!#4to;putShortMSB!#3,<add!sC=lor!sC<6shiftl!z:m:Z_DEFLATED!t`=su!#5+s9ds_w_bits!#3>?2!#3>F2!{U=or!#7S=leb!vgm>Z_HUFFMAN_ONLY!zozategy!uH>t!wot8ds_level!wPG!#9Zs;PRESET_DICT!{{=modulo!x:m6wrap32!}<Br!w1tcs_adle!t#t7!yS%m!uG<4land!#8fscset!uGl!#6a+<!sy$32_ini!#:ktBUSY_STATE!t%V!#=%5<if_eq_r30f14K!#?4:1!t;i6hp_psm!u0jhp_if!u0&!syi=hp!zG$!y+\!sz69!sz$!#?dY!sv68hp!#FO$!uim!#GK+!szjfst!wa`!{i37!{i&C!#Pm&zlib_head!}rh!#NH1H!t46_spec!v<i5hkeep!u,f!#8\%8Z_FINISH!#7=vwra!tyn<Z_STREAM_END!y-n?!wx'trailer!#W}r5cstrm!#Mjg>!s~&DeqCore4pu!#E9-!#Rx2list02!xGs;cs_total_in!tJB!#Ahs8set!yl%!#DT;opp!|xi7hp_puts!stm!{uj!xs2<!zu&!t{[!#4~@59core_tail".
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
Proof. ltac2:(KReplay.run1z_chk (kr_t_ZdHzFront14U ()) [] "##H\p%1p%2p'2g0000S10g001PS11g001nS12Q!s9$2NS13g0030S14O1O2S15g003NS16g004if0O1O1!sS%6HS17Q!sG$6hS18g007FS19g007cS1:f0O1g009>S1;O2!s2%\S1<Q10Q13Q14!s9$:<S1=f0g00;[S1>g00<9S1?O1O2g00<^Q14g00=@O2S1@O4Q!sf0!s^$>OS1A!s5$O4n010!s#$20000i201spB2120S1B!ty%?1S1CQ12!s%;g00?KS1DQ1DO2Q14!s'HS1Eg00@YS1Fg00AgS1G!tt0O3O1Q1Ff1O1O3i211ppB0121Q11!sN$7!s+$8Q19Q1:Q!w2$BDS1Hg00C_S1I!sH/g00E8S1Jg00FTS1K!uz$GmS1L!sL$4!sn'Jf0O1Q!wA+HJS1MQ1Mg00HgS1NQ1Lg00IGS1OQ1Ng00J\S1Pg00K9S1Q!x&&LSS1Rg00M1S1SQ!s%&?O1O1S1TO1S1UO1S1VO2Q1RQ!s8%WO2O2Q!s:%N!t`%g00MVS1Xg00N3S1Yg00NPS1Zg00OiS1[!yk$2g00QES1\g00QbS1]!u5%R!tA/^!t&%;!u_'\Q!sM/g00S;S1_!sU&O1S1`!th&?O1!sZ'9!sZ+!sC$^!sF$!sZ'S1a!yX1!s4?!sh$O2S1bg00S`S1cO2Q1b!sK-101S1dQ1P!t3'!s%+!tp&O1S1eO1S1fg00U<S1gQ1dQ1fO2!t$%hO2S1i!x5+S1jQ1K!s%$ig00U\S1kg00VmS1lg00WMS1mg00XfS1nQ1i!t-%o!vc'U!s6%p!sp%qO2S1rg00Z>S1sQ!sM&_!s%Ce!u/'!s$3S1tO2S1uO2S1vQ1i!u}3wg00Z\S1xQ1nQ1w!yu$\7S1y!u`%zg00]QS1{O2S1|O1S1}!um-~Q!|_0!~c1Q1=Q1}Q1>!vu%2S20Q1@O4S21O3!s_A}Q!#3@'S22O3i22!x/$122!u0+23!sY$CQ1EQ1F!yQ%!~$+31d!~$$3!~$$E!y{$EQ1~Q1FQ20O1S24Q1FQ1}O1S25!t$1!sP$CQ1Ef0!sx+!~u-EQ25!sI+!t#'!#3%+Q1HQ!~w1Q1JQ1Kf1Q!~h51!vj+Q!~c$!}Q$LQ!~Y$!z]$Q!sI%!}l$!}x6Q1XQ1YQ1ZQ1[!tw$2!}3&!s\$!}M81!|q+!}661!}6/!}%V26Q!||$26!y}227!uE$fQ1gQ27!|X+O2S28!yf,29!|U&28Q1kQ1lQ1mQ1nQ28!{0$2:Q!|4%O2Q1sQ2:Q1t!uY$28!t=3;Q!{7%2;O1Q!{2%Q1{!t3%<!t?-=!xR$Q2<O1!xs-001!xh91FQ!{k$2>!xp32=f0f0!sj0!yT3S2?!sm-zO1S2@Q!s:0wO1!s7-!yp%j!s@$vO1S2A!s1$iO1S2B!zq2!sm0rO1S2C!tp5!s/'9!uk&8!uk3S2DQ2D!{t3!u;2E!{l'BQ!s2+!}6'!t@>!v;3S2FQ2F!t:@g00^lS2G!sx$~!v//!~L'0!u820S2HQ2H!sH'!sa&!sX2!s,&g00`?!u3,O2S2IQ2IO7S2JQ2JO7Q2Bg00`YS2Kf0Q1hO2O6Q2CQ2KQ1iQ1q!s6%A!s6$rQ1u!s6$1F!~Y'jQ!#6n&!uX-!tE$afS2L!sG+O3O6Q2@g00c9Q1w!zl%6Q2>g00dMQ1z!zw%6Q25g00e]!z@$O6Q24g00fl!#6a/!tO0~Q20Q1}!tO3Q2L!sB+!tJ$!#6A&Q23!v;+O3e!#7H27Q15!s_$1Q22!s{23g00h@!sU0!sO&O5!t0/!syB!}y-O!tZ/S2MeQ2Me!so<B!sU0eg00iTS2N!xU&k3!s>$6g00l^!#D'+Q!sG%O3e!z,$0o").
Qed.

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
  ltac2:(KReplay.run1z (kr_t_ZdHzFront14U ()) [] "##]7p%1p%2p'2g0000S10g0030S11g006hS12g007FS13f0g00mjO2O!sA$HS14Q14g00?1S15g001nS16Q!s%:g00?KS17Q17O2Q11!s'HS18g00@YS19g00AgS1:Q10Q11Q14!s}$0!sM&;!tk$9\S1<!s;%f3g00=@S1=O4!sS$;g00N3S1>g00o=S1?f3!u>$9>S1@O2Q!s_/10US1AO4g011lS1Bf3O1n010!s#$20000!s41O3O1Q19f3O1O!vE%`?S1CQ18Q19f2O!uE$>Q1?f2O1Q!t=%!td%5!sJ%Q!uN0;f0!t],4Q1AO4Q1Bf4!tS3!tE'4!tE%Q!t@+3O1O2g001PS1D!uq%XfS1E!ui%13G!t5$0Q13Q1?f4!u~$LSS1Fg00M1S1Gg00<9S1HO1O1S1IO2S1Jg014_S1Kf4g0166S1LQ!y:$Z>S1Mg00WMS1Nf0O1Q!sn$S;S1OQ!s%6!s{$!s$,S1PO1S1QO2Q!sx$Q!ss$VmS1RQ!sv+Q1G!s%'!se&S1SO1S1TO2Q!sb0Q!s]4S!sU%UO2S1V!sSC!s%%!tt1S1W!t43g016VS1X!sa%!sy4!s>&!tk9!sC&U!sC?!t?'g0182S1YQ11O1O3!s$22Q1Kf4!sg'Rg00U\S1ZQ1VO1S1[!tO&!t,+[!t>0R!s:$!us,O!s%:P!wu1!v/%\O2S1]!t/3]!t/&!t}22!zt-101Q!#3h$NS1^!tK%0!zL%g00QES1_Q1@Q1?f0!{&%18RS1`f0g019kS1a!sA'1O2f!}<2!sp$!|E'!s{%1Q12Q13g007cS1b!t>%@O!}<$=Q1A!|^24i201spB2120!s+/i212st!s2$1S1cQ1;!}p5f!}E1i221ppB0122Q!uJ'Q1^!}/0!sV$I!x5%3!vf-NQ!}a%O1S1d!y;6d!yq;d!ym$S1e!sB9!{,4Q1X!t9-f!s\6f!t9;f!{$;f!t6/!zw?3!zH-ZQ1eO1S1g!yi3g!zr6dQ!z>%h!sS3h!z>H!yS%!#7#<<!#70,0f0Q1`!w~35!w~-5!w~35!vk%i!v96i!vk;i!w~&j!sB9!w~;!t9&k!s\6k!t9;k!w~;k!w~GS1l!uk0!x%%jO1S1m!wT3m!x%6i!x%&n!sS3n!x%:S1o!x+3S1pQ!~f$Q1p!x:'p!sK1S1q!~]/Q1bQ1q!~YB!}t'5!#<;&J!y9F!y1,f0Q1Kf6!x|36!wi%r!w76r!wi;r!x|&s!sB9!x|;!t9&t!s\6t!t9;t!x|;t!x|ES1uO2S1v!un0!y#%sO1S1w!xR3w!y#6r!y#&x!sS3x!tJ8S1yO2S1z!y&5{!y&'{!y&%S1|!xq4|!xqJ6!xq'!s`+!xV%lO1S1}!t7'}!t7%!sz-!yEJKf7!y=37!x&%~!wP6~!x&;~!y=%20!sB9!y=;!t9%2!#@E52!#@A:2!#@=:21!#3;FO1S22!vT&22!#6},1f0!wO7S23!wR,7!wR'D!vu'^Q1vO1S24O1S2!w3%5Q18f0!sU+!#<e$S26!s\-!sY$7Q!s:-f6O1!s6$C!s6,O2S28Q27g01:HS29Q1uf6O2O6Q25g00e]S2:!sr$O6S2;!t#$`Q24!uS'4!vz%<O2S2=O1g01;VS2>Q24Q2<O2O6S2?!y7?2=Q1=!zF2eQ!sZEA!sZ3i231bn0112301!|3%pB2123!{:4oO1S2@!u7'@!{:f!~a$20O1S2A!~422A!~a6~!~a%2B!sS3B!yn9!yf$C!u$'C!yf&!yJDzO1S2DO1S2E!xt/!s?&F!y0728Q2FQ29Q1y!xt'EQ2:!sY$O6S2G!xo'D!t\'D!xo%HO2S2IO1Q2>Q2DQ2H!xj%J!x6@I!xj8!sZD!xj4!xe7!xy9!#;$F{!#6D3{!#6D[}!ynN2!xA92;!s[@4!vb8!sZD!vbH!u?,2@!u?OC!u?9G!s[@D!u?8!sZD!x{\!ug9!t;5c!t,'3!ta%!#Xj$g01<d!s9$6!so&!x|%!t'5!s:+g00l^Q11f1g01>Cf1f0O2O3ei241fpB0124!s+$0o").
Qed.
