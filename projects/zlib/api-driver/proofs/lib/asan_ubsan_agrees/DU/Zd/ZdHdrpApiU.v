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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdHdrpApiU () := KReplay.lz_vm "#$&9I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!t4l6ZIface5ZCall00I47Corelib4Init9Datatypes4list!sF/7Numbers7BinNums1Z00C!sd15Logic8eq_trans!t&=prod00C!uJk:!vX&Hpk3hpkC!tF;3fst!vgs4ZRet!vf?bool!ubn7!ub&Ad!yD-CheckC!zGx8set_strm!t,y=cstrm_of_callK!yHA1!tRy:zret!tQ$sC!y4r>Z_STREAM_ERROR!zX=orbC56Stdlib6ZArith6BinInt1Z3eqb!upy7ds_wrapK!~D?2!sD=8positive!sKI3!uv<4andb!sD=neg!uxz9ds_status!yrzINIT_STATE!t/y<ds_lookahead!x6@1!yw=le!v}~w_size!#4L}wrap!x+zcset_adler!}7}!#6[o9!t+&Lz;!u,$32_upd!wCzcs!v:r!#64%7zlength!xCzset_insert!t/y?set_block_sta!t4{<!#=/%!t1q!yV,:clear_hash!xNs6zskipn!#4><su!#4>yCset_match_availabl!#4Hy@!t8,!{3~!z&%prev!t4~te=set!#9\+!t2l!#FJ&=setdict_outer!y,<6to_nat!yM=add!#6Gvfill_window!v}z!#9]$vail_in!#35y!t2$next!t1|!#;t$input!#38r;arr_of_lis!#6My;!#<x$!#7W}9MIN_MATCH!u8zcs!yZ~!xO&!yX~!#?8%!yVx4Z_OKI!#WT62eq00K!s@;!#Q$\2DU2Zd:ZdHdrpApiU=hpk_wrap_back!#Y0;ind_!#B/l!#Xh,>hpk_!#=je!uO%7!uO%U7hpk_sss!supb!suk8!su$ins!x5m<!sy$!#Xbr!wn-?hpk_!#9if!u14A!u1&!#<Y,!t&t!#>de!t&4C!t&'!#@vf!t+4D!t+'!#C3g!t,4G!t,1!#ELt!#A{&F!#aG&etDictionary_!#`Ey:ds_pending!t/l!#BP+=flush!t/t!#Ol4!#[@q!#Db,putShortMSB!#Ym=o!#Fk=shiftl!tjl!#;O%:Z_DEFLATED!vvy!#[8$bit!#dzvHUFFMAN_ONLY!u5y!#D5%ategy!x#>t!#QVy8ds_level!#d}F!#j,y;PRESET_DICT!z]=modulo!xRs6wrap32!{|B!|D=4lan!#Ojv<!#_3&ini!#J=y:BUSY!#gP$!#sS;6option!#sUm!tQ0>set_last_flush!#gt?3K!tsC1!sHD2!#<Ul>wr_!#6r-!t#a;ZdDeqEarlyU<pj!#I,$!#Cw_!s~5>!s~,!#9{_!#Fp3_fp_wr!txnB!tx'!y1,!z>l!#@L&C!$$~&zlib_header".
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
  ltac2:(KReplay.run1z (kr_t_ZdHdrpApiU ()) [] "#$SFp%1p%2p%3p%4p%5p%6p'2g0000S10g001Vg002nS11g003NS12O!s0$lg004JS13Q!s%&2Q12O!s'-S14g004jS15g006BS16Q!sx$6_S17g0086S18!sa$0Q17O2S19g008Vg00:9S1:f2g00;XS1;f1O1O2S1<O1S1=g00=<S1>!s^%Q1<g00=\S1?Q!sP%g00?=S1@O2O4S1AQ18Q!t$$@\S1BQ1Bg00A9S1Cg00AVS1DQ!s~%Eg00C4S1Fg00CRg00D7S1GO1O1S1HO2g00D\S1IQ1CQ1EQ1FQ!sC$2S1Jg00E:S1KQ!sz$EXS1L!sz$g00G8S1MO2O1O!v5$!sI&HYS1N!sI'J<S1O!sI%Q1A!v-'1Q12O1Q19Q!vB,!s:%O2S1Pg00JZS1Qg00K7S1Rg00LWS1S!sT$0Q1JQ1:!v8%N6S1Tg00OWS1U!ua&Vg00Q5S1Wg00RTS1XQ1VO1f0O2!tu%<n010!s#$20000Q1OO2S1Y!t}$T3S1ZQ12f0O2S1[O2Q!wP&!u$'!tO%!vC%O!vV$UKS1\g00VlS1]g00XRS1^g00Z5S1_Q1YO1!sP$!s'/Y!tP-100S1`g00[SS1aQ12g00\jS1bQ1[Q1RQ1`O1O2f0O3O4!t[3Yf0O4!sr1Q!yP,SQ1:g00]GS1cg00_1S1dg00`XS1eg00b>S1fQ1\Q1]Q!u#$cbS1gg00eAS1hg00eaS1i!tT$HO!{}%f>S1jQ1:f1g00g]S1kg00iAS1lg00jdS1mQ1U!zc&lES1nf0!xg%!ul$[!wG$!xP$oQ1ig00maS1pQ1oO1Q1N!s-$O!|i$qQ1pQ1q!sR%r!sB$r!so-bg00oC!zc/sO2Q!s'%!x:$tQ1mQ1lQ1kQ1UQ1tO1g010cS1u!tn&O1O2g012ES1v!s913fS1w!s9-O2S1xQ1DQ1:f4Q1;f3!t@%yO1S1zO2S1{Q1?!t5${!t5$5ES1|O2O4i201xi211si224dictn20011!z3$121!s%$2!zJ01!s41O3O1S1}Q15!{@&~Q15f!xh$=!zH$8g016ZS20Q14!sL$6!xj'8Q19f!x{/y!tt$!u5$Q!#3C%2!{5%9Q1B!s%$CQ1z!xZ$Q!~f&z!w%-2!~>&Q1LQ1yO1Q!~W3!wl$y!{S&!ws$21!~M9PQ1Q!{@$!~-'22!~-$yQ1T!vg$yO1S23Q1WQ1XQ23O1f2!}r'y!}r724O1Q!}m%2O2S25O2S26!}p<z!y]&!{`&Q1_Q!sh%!}\12!|h2S27Q!}W$Q1bQ25Q1RQ27!}R$2!}R624f2!}RA!yl'6Q1;f5!w'%8O1S29O2S2:!yl&2:O1Q!yg%!yU7S2;!yXC!y/$!vq$<O3f0g0174S2=!yI':f3Q1;f!}O%2>O1S2?O2Q!yj6!u3'2>!yb&2!yb-@!t9$2?O3e!yf-DQ!sx%A!yn/2A!yn/B!yn,2>!yn:!s?%!yn&S2C!{c%Q!{^G:f5Q1;f4!s`%D!u0&4!u0+!zaJ!uC&DO1S2!#;e-2FQ1:Q2D!zy&!sG%G!zy'GO1f3!zy&2D!zy8H!zy+3O2S2IO!#9h;2!#9h$S2J!zy1H!zy6H!zy3K!zy-I!zy$K!zy$3O3S2L!z|5Hf3!z|I7Q1;f6!v&%MO1S2NO2S2O!z|'O!z|@!zk9!vc%PO3f0Q!zf%2<!zP82!sY%2<O3eQ26!y+=!xQ8!y=,!w049!#3$4!xx/29!xp/Q!xp$8!xp'!}y$R!xp'RO1f4!xp%S2SQ28!xs8T!x14S2UQ2T!x43V!x4,!yJ%4O2S2W!x>$V!x>$4!#496Tf4!x;I8Q1;f7!uM%XO1S2YO2S2Z!x;'Z!x;@!x,+!ux$[!x,%J!w[=!#@6/Q1cQ1dQ1eQ!#?z,Q1gQ1hQ1i!ud%!us35O2S2\!}]$8Q10f0!ww=N!ww,!wt$M!wt'!zq$]!wt']O1f5!wt'^Q2M!wt8_!}#6_!wq3!#C<$5O3S2aO2S2b!#A|%Q1j!tP$`Q1kQ1lQ1m!tV$`O1S2cQ1nQ2aO!#@x'2b!#Ai'2d!u~$pQ2dO1Q1N!s-$!tw%e!s=$e!sM%f!sB$f!sj,!#AR12g!#AR/2gO1Q1uQ2c!sX%v!s0+w!s0&O2Q!~2%h!xu'h!xu+!xa+!ve$i!xa%Q!xa~6O2S2j!xa$!xY6f0!vy$X!xK'!{%$k!xK'kO1f6!#73&X!xH8l!}>6m!x7$6O3S2nO2S2o!x72m!x71mO1S2p!x7$n!x7-o!x7,q!x7'q!x7&q!x7'r!s=$r!sM%s!sB$s!x7=!#Fc02t!x7&p!x7+p!x7+p!x7'!~-$u!x7'u!x75!vQ$v!#>f&NS2w!wpT!}I&!wf12^!u+&xO1S2y!s3&!#Bh$S2{!s-&|O!|C+}O2S2~!w2&S30!w5'|!w51|O1S31!w5$}!w5-~O2S32O2S33O1S34O2S35!w>&35!w>%3!#BR$36O2S37!s@$7O1S38O2S39!sH$9O1S3:O2S3;!tp%3<!wH$S3=!s-&>!s>&?!wS03?!wS%31!wS'!s0'w!s0&S3@O2S3AQ2MQ2Ng018fS3B!|?&3?O1S3CQ14!|S%f0!|U$S!{A$!#A<$3i231ppB0123S3DQ!sb,>O1S3EQ!s:0=O1S3F!s:1<O1S3G!s:1;O1S3H!s:1!uz$I!s:1!vF$J!s:15O1S3K!s:14O1S3L!s:1!wW$M!s:0!x4%N!s:1{O1S3O!s:1zO1S3P!s:1yO1S3Q!s:1xO1S3RQ3DQ!#Ff+SQ2M!ws&SO1S3TO2S3UQ3Qg019DS3V!s]$O6Q3Pg01:gS3WQ!zg&O6Q3Og01<6S3XQ!zt&O6Q3Ng01=ES3YQ!{%&O6Q3Mg01>US3ZQ2|Q32!s;%Lg01?lS3[!uw$O6Q3Kg01APS3\Q30Q34!sM%JQ3WQ35Q36!s6%IQ3XQ37Q38!s6%HQ3YQ39Q3:!s6%Gg01BlS3]Q!z`&O6Q3Fg01DHS3^Q!zm&O6Q3Eg01EfS3_Q!zz&O6Q3Cg01GES3`Q!{/&O6!wj$AO1Q3ZQ3?Q3@!s;$2=Q1!#8V%3aO5!#8&A3A!sQ&b!#3p%3b!#3p02iO3eQ!#3bg!x;%c!xH&d!s-&e!s-&f!#3W'3gO2S3h!#3W'i!#3W%3f!#3W/3fO1S3jQ1nQ3g!#3W+3hO2S3kO2S3lO1S3mO2S3n!#3W&n!#3W%n!~8%oO2S3p!s@$pO1S3qO2S3r!sH$rO1S3sO2S3t!tp&u!#3O%v!s-&w!s>&x!#3W0x!#3W%j!#3W'j!#3W'!s0$S3yO2S3z!#3W$!|~-!{r${!}:1wO1S3|!s:1vO1S3}!s:1uO1S3~!s:1tO1S40!s:1rO1S41!s:1pO1S42!s:1nO1S43!s:1mO1S44!s:1lO1S45!s:1fO1S46!s:1eO1S47!s:1dO1S48!s:1cO1S49!s:,3T!s2$UQ49Q3V!yZ$O6Q48!}4$c!{p'47!}4$d!s6+6!}4$e!s6+5!|3$fQ3k!s6%4Q3[!u3$O6Q43Q3\Q3iQ3m!sC%2!t'$nQ3o!s6%1!t'$pQ3q!s6%0!t'$rQ3!}R&~Q3]Q!y=&O6Q3}Q3^Q!yE&O6Q3|Q3_Q!yM&O6Q3{Q3`Q!yU&!}}&z!}}&xQ3y!sK%!}rFz!}r%4!#W#&4:!}r6i241bn0112401020101pB2124!#C|q!#LJ%UO!#LJ%S4;O2S4<!#Bb1U!#>S0UO1S4=Q1nQ4;!}z,4<!#Bb'4>!}q&4>!}q%4>!#AX$S4?!s=$?!sM%@!sB$@O!#Bb:4A!}\04A!}\%4=!}\'!s0'w!s0&O2Q29O2S4B!v|'B!v|2[O3e!#Gjz!#G`$2lO!#FP&4CO2S4D!vl2l!vl1!}C$E!vl$C!vl-D!vl,F!vl'F!vl&F!vl'G!s=$!#S/$4H!sB$H!vl=I!vl1I!vl&E!vl+E!vl+EO!#FP,4J!vl'J!vl2v!#KY$!#9_Z2xO!#96&4KO2S4L!#96&4M!vL'x!vL1xO1S4N!vL$K!vL-LO2S4!u[$PO1S4QO2S4R!vU'R!vU&R!vF%SO2S4T!s@$TO1S4UO2S4V!sH$VO1S4WO2S4!#D8$S4Y!#9-$4Z!s-&[!s>&\!vj1\!vj&N!vj+N!vj+!s0$S4]O2S4^!#9624\O1S4_!#6N/4[O1S4`!s:1ZO1S4a!s:1YO1S4b!s:1XO1S4c!s:1!uM$d!s:1!uq$e!s:1RO1S4f!s:1QO1S4g!s:1!w&$h!#8>,R!#8>&hQ3ZQ2xQ4!#7i%gQ3[!sV$O6Q4fQ3\Q4MQ4Q!sC%eQ3WQ4RQ4S!s6%dQ3XQ4TQ4U!s6%cQ3YQ4VQ4W!s6%bQ3]Q!w`&O6Q4aQ3^Q!wh&O6Q4`Q3_Q!wp&O6Q4_Q3`Q!wx&!#7Y$4^!#7Y$4\Q4]!#7YJ4^!#7Y%i!{m'i!#BMo3S!{l,jO2S4k!{l+l!#A|&S!#A|0SO1S4m!{l$j!{l-kO2S4nO2S4oO1S4pO2S4!#Rm&4!#Rm%4!#rU$4rO2S4s!s@$sO1S4tO2S4u!sH$uO1S4vO2S4!#Ad%4x!{d&y!s-&!#Pg%4{!{l1{!{l&m!{l+m!{l+!s0$S4|O2S4}!{l4{O1S4!#A@04zO1S5!#A@04yO1S5!#A@04xO1S5!#A@04wO1S5!#A@0!uM$5!#A@0!uq$5!#A@04qO1S5!#A@04pO1S5!#A@0!w&$5!#A@,!#A+'58Q3ZQ3SQ4n!yz$57!{l$o!{l$56!{l$lQ4p!sC%5!{l$qQ4r!s6%4!{l$sQ4t!s6%3!{l$uQ4v!s6%2!{l$!#?o'51!{l$x!{\'50!{l$y!{l+~!{l$z!{l/}!{l&{Q4|!{lL}!{l%59!{l&59!{l6!#@B~!#@B0TO!#@B&5:O2S5;!#<T1T!#9-0TO1S5<Q1nQ5:!|@,5;!#<T'5=!|7&5=!|7%5!#?8%S5>!s=$>!sM%?!sB$?O!#<T:5@!{z05@!{z%5<!{z'!s0'w!s0&!#@B&5A!vw'A!#@B5!vw}2LO2S5B!v]2K!v]1KO1S5CQ1nQ2L!v]-B!v],D!v]'D!v]&D!v]'E!s=$E!sM%F!sB$F!v]=G!v]1G!v]&C!v]+C!v]+C!v]'EO2S5H!v]'H!v]2PO3eQ2F!#Cyh2\!vG1!#dJ,!#iH;5I!vk05IO1S5JQ1n!#z5$!u~%2\!vj,K!vj'K!vj&K!vj'L!s=$!wI$S5M!sB$M!vj=N!vj1N!vj&J!vj+J!vj+JO!#hZ,5!#sf&5O!~B5!#CwI2W!#:d&5P!vJ,2S!ti&Q!v11QO1S5RQ1n!#y@$!v1&WO2S5SO2S5!}u$UO2S5V!v:'V!v:&V!v'%!sR$X!s@$XO1S5YO2S5Z!sH$ZO1S5[O2S5\!tL&]!#:f$5^!s-&_!s>&`!vO1`!vO&R!vO+R!vO+!#D{$5aO2S5bQ28Q29!#8j+5`O1S5cQ!#b@,3TO3!#b-%5d!sP-_O1S5eQ!s:0^O1S5f!s:1]O1S5g!s:1\O1S5h!s:1!uc$i!s:1!v/$j!s:1VO1S5k!s:1UO1S5l!s:1!w@$m!s:1QO1Q5d!#a308!va&nO1S5oO2S5pQ5mQ3ZQ5QQ5!#Ch$5lQ3[!sy$O6Q5kQ3\Q5PQ5!#Cu$5jQ3WQ5VQ5!#Cu$5iQ3XQ5XQ5Y!s6%hQ3YQ5ZQ5[!s6%gQ3]Q!xA&O6Q5fQ3^Q!xI&O6Q5eQ3_Q!xQ&O6Q5cQ3`Q!xY&!#;O$5b!#;O$5`Q5a!s;$!#_o%9O2S5q!#;ZC5b!sQ&r!|>'r!#7a5!|=B!|,+5n!{z1!vh$s!{z8tO2S5uO1S5vO2S5w!{z'w!{z&w!z[%xO2S5y!s@$yO1S5zO2S5{!sH${O1S5|O2S5}!x#&~!{r%60!s-&!#qa$S62!{z062!{z&s!{z+s!{z+!s0$S63O2S64!{z362O1S65!y`061O1S66!s:10O1S67!z01~O1S68!s:1}O1S69!s:1{O1S6:!s:1yO1S6;!s:1wO1S6<!s:1vO1S6=!s:1uO1S6>!s:,5oQ5dQ5pQ6>!yO$nQ5!#C,$6=!{A$u!{A$6<!{A'!#C:$6;!{A$wQ5x!s6%:!{A$yQ5z!s6%9!{A${Q5!#Bm$68!{A$}!zi'67!{A$~!{1'66Q3_Q!wp&O6Q65Q3`Q!wx&!{A%64!{A%62Q63!{f%!{6E64!{6%6?!{6&6?!#?q~!#?q,2I!#?f1H!#?f0HO1S6@Q1n!$=v$!{r&I!#;y'6A!{i&6A!{i%6A!#:o$S6B!s=$B!sM%C!sB$!#Y^,!#;y16D!{T1D!{T%6!#]:%v!s0+w!s0&!#?e&6E!vQ'E!#?e5!vQJ2;!$0?+!sY-0!w+?8Q19Q2CQ2@!$=dJB!w#$>!#}\&>O1S6F!#}\%6FO1f!uM$O2Q2>!#@\66GO!$5i&!vq$HO!$5i<A!w'&!#mg,!se%O!wF+OO2Q6G!$'e16I!#If+6HQ1RQ6IO1O2f1!$0N56Gf1!$0NB!wj%!#]^&6!#]^+!$5MI2?!wYB}Q1~O3e!#;Z'!$=G$O6!sF-!s:%3e!x45g01Hgf2f1f0O3!#~j%!sS&i251dpB0125i262zc!s2$6!s+$1o").
Qed.

(** deflateCopy's new state is the source with its five blocks replaced *)
Lemma hpk_copy_shape : forall s b0 w p h b,
  hpk (set_pending_buf_blk (set_head_blk (set_prev_blk (set_window_blk (set_self_blk s b0) w) p) h) b) = hpk s.
Proof. intros; reflexivity. Qed.

(* ===================================================================== *)
(** ** |wrap| through deflate() and deflateParams() *)
(* ===================================================================== *)

Lemma wr_zlib : forall s, ds_wrap (fst (deflate_zlib_header s)) = ds_wrap s.
Proof. ltac2:(KReplay.run1z (kr_t_ZdHdrpApiU ()) [] "#%@&p%1p%2p%3p%4p%5p%6p'2g0000S10g00E:S11g00A9S12g01JOg01L0S13g01MQS14g00:9S15g0086S16Q10Q11Q12g00maS17g01O2S18f0g00eaS19Q16g003NS1:!sQ%Q17f0O1g00J<S1;O2O1g01PQS1<Q1<g01PnS1=Q19g01QNS1>Q1=g00\jS1?g01RiS1@!sg&C4S1Ag00CRS1BQ!s%$g00D7S1CO1O1S1DO1S1EO1S1FO2Q1AQ!s8%GO2O2Q!s:%=Q16Q1:g00@\S1Hg00JZS1Ig01TIS1Jg01UhS1Kf0O1O2g01WJS1Lg01WgS1Mf0O1!s}$BQ!tA'N!t&%;!s}%Q1LQ!sM/g01YFS1O!sU&O1S1P!th&CO1!sZ'2!sZ+!sC$N!sF$!sZ'S1Qn010!s#$20000!s4?!sh$O2S1Rg01YkS1SO2Q1R!sK-101S1TQ1?!t3'!s%+!tp&O1S1UO1S1Vg01[MS1WQ1TQ1VO2!s$%S1XO1Q!x7%Q18!s%$Xg01[mS1Yg01]DS1Zg00RTS1[g00OWS1\Q1X!t$%]!v]'E!s6%^O2!w/&]dS1_Q!sG&O!s%CU!t{'!s$3S1`!wX%X!uk3ag00N6S1bQ1\Q1a!zE$^BS1cO2!tO$_bS1dO2O1S1e!uX+S1f!wl$6g016ZS1g!yR%AVS1hg006BS1iQ10g01aCS1jQ1:!xE$g004J!|<$!s9%O2S1k!|3$=<S1l!s@-g01aeS1mQ13Q14Q15Q!|u-Q17Q18f2Q!|f$Q!|a/2!tq-nQ!|Z$!{C$9Q!|P$!xO$@!sL%!{^$!{j6Q1HQ1IQ1JQ1Kf!wM$!z}&!s\$!{?82!zc+!{$62!{$/!zsWoQ!zn%o!x%3p!uE$VQ1WQ1p!zJ0q!zJ4qQ1YQ1ZQ1[!xV$qO1S1rO1S1sQ!z+'Q1_Q1sQ!y@%S1tQ1q!t@3uQ!y>&uO1Q!y9%Q!y4'vg01cJS1w!|B%2g01ch!y-$15EO2S1xO4Q!xS0Q!sZ$dJS1y!x}%4!t>1O3O1Q1h!wK$3f!xk11!xk61!ul-!xh:1!xhL1!xh-1!xh<1!xh?1!xhcz!xh&z!wN3{!xh-{!xh0|!uz+S1}!}Z%Q!}U$Q1hQ!}K$!wD,!wR1!|z3f0!yR'8f3!w463!w4E3!w4L3!w4-3!w4+S1~!w733!w7?3!w7b20!w7$S21Q20!w:222!w:,22!w:/23!|j023O1O1S24!|g024!|g&Q23!t$35!|d&25O!|d326Q!|_+Q1xO4!{z'3!{z'n!xS\!xK'4!xK+f0!x9<4!x96S27!x<94!x<-4O!|J;4!wt&S28!x<84!x<LS29!x?::!|P%2:!w:3;!x<-;!x<0<!x<1<O1S2=O1S2>!x?1>!#6$&2?!x-'?!x-5@!x-:4!x-'~!x-d5!wr$!w~:5!w~8A!w~+f0!w]35O!|p>!sC'S2B!w]7S2C!|vHD!|v&E!wL-E!wL0F!wL1FO1S2GO1S2H!wL1H!wL+I!wL'I!wL5J!wL:5!wL%g018fS2K!wH'!|1:!w%$!{Z&;!uB+L!uB&M!uB-M!uB+S2NO2S2O!uE1OO1S2PO1S2Q!uE&S2RO2S2S!uK$Q!uK$S2TO2S2U!uN'U!uN&S2VO2S2W!uT$S2XO1S2YO1S2Z!u6$g!xD&!uT&i201zpB0120S2[Q!u[+!s^%\Q!s:0WO1S2]!s:1UO1S2^!s:1SO1S2_!s:1!uJ$`!s:/!}x$2[g0174S2a!s;,O2S2bQ2`g01dlS2cf4Q2NO2O6S2dQ2_Q2cQ2OQ2RO2O6Q2^!s6$SQ2T!s6%]g01fES2eQ2UQ2V!s;%\g01g]S2fQ!v7&O6Q2Zg01i7S2g!ud$O6S2h!xN$mQ2Y!y$,S2iO1g01jGS2j!s@0O!}MJ2i!~:5eQ28!~9d6!~9?6!~98k!~90!}y66O!#6UJ!{I+l!{I&m!{I-m!}e0n!{F1nO1S2oO1S2p!}e1p!}e+q!{='q!}e5r!}e:6!#63%!}`>!#5c,!#5<%!uy'!uB&s!uB&t!uB-t!}e-uO2S2v!uE1vO1S2wO1S2x!}e+yO2S2z!uK$x!}e&{O2S2|!uN'|!}e+}O2S2~!}e%30O1S31O1S32!}e2!uT$!}`&33!u[,!sY%4Q!s:/2~O1S35!s:1|O1S36!s:1zO1S37!s:1vO1S38!s:/f5O1!s6$a!s6,O2S39Q38Q2cf5Q2u!}V$3:Q37!}F$vQ2y!|0$36!s6$zQ2{!s6%5Q2eQ2|Q2}!s6%4Q2fQ!uv&O6Q32Q2g!uK$O6S3;!}G&31!}G-3<O1Q2j!s;0!}BK3<!#804eQ2B!}Bd7!}B?7O!#Fh=f0!|z7!zP'3=!zP%3>!zP,3>!|l/3?!zM03?O1S3@O1S3A!|l03A!|l'3B!zD&3B!|l43C!|l:7!|lE!#4>,!#3o%N!u=+!#=j%3!#=j,3!#=j+S3FO2S3G!u@1GO1S3HO1S3I!|g'3JO2S3K!uF$I!|g%3LO2S3M!uI'M!|g'3NO2S3O!|g&PO1S3QO1S3R!|g27!|g/S!|g-!sY$TQ!s:0OO1S3U!s:1MO1S3V!s:1KO1S3W!s:1!uE$X!s:/f6O1!s6$a!s6,O2S3YQ3XQ2cf6Q3F!|g%ZQ3WQ2cQ3GQ3J!|7%V!s6$KQ3L!s6%UQ2eQ3MQ3N!s6%TQ2fQ!uv&O6Q3R!|g$P!|g%[!|g'Q!|g/\!|g&Q!|gV\!#724e!yCQQ!yC+]!yC&^!yC-^!yC-_O2S3`!yC1`O1S3aO1S3b!yC+!xu$d!yC$b!yC&eO2S3f!yC'f!yC+gO2S3h!yC&iO1S3jO1S3k!x11!s?$l!s:1hO1S3m!s:1fO1S3n!s:1dO1S3o!s:1!u'$p!y%73YQ3p!xr&_!xr%qQ3o!xb$`Q3c!xB%n!s6$dQ3e!s6%m!xr$fQ3g!s6%l!xr$h!xr+k!xr$i!xr%r!xr'j!xr/s!xr&j!xrVs!xr6i211bn0112101!#Mv$pB2121!#LBh!#=]$2C!yR+t!yR&u!yR-u!#6-/!#=U03vO1S3wO1S3x!#6-0x!#6-'y!yF'y!#6-4z!#J[>e!uor!#K0329!uo+{!uo&|!uo-|!uo0}!uo1}O1S3~O1S40!uo040!uo'41!uo&41!uo442!#Qr>!uos3Q19Q21!#Bt,1!uQ/4!#Y[043O1S44O1S45!uQ15!uQ+6!uQ'6!uQ57!#YM>e!#TDk2D!uF-D!uF08!uF18O1S49O1S4:!uF1:!uF+;!uF';!uF5<!#R?@!#7M>!z0$2L!tw-L!#7/+4=O2S4>!tz1>O1S4?O1S4@!#7/&4AO2S4B!u$$@!#7/$4CO2S4D!u''D!u'&S4EO2S4F!#7/$4GO1S4HO1S4I!#P]/!s?%J!s:1FO1S4K!s:1DO1S4L!s:1BO1S4M!s:1!u'$N!#QU5Q2bQ4NQ2cf4Q4=O2O6S4OQ4MQ2cQ4>Q4AO2O6Q4L!s6$BQ4C!s6%KQ2eQ4DQ4E!s6%JQ2fQ!uM&O6Q4IQ2g!u<$O6S4P!#7/%4H!#7/,4Q!#7/$!s;/!#7/J4Q!#Q$~2l!x|-l!zu0R!xy1RO1S4SO1S4T!zu1T!zu+!#Wf&4U!zu5V!#OOa2s!tw-s!zu-WO2S4X!tz1XO1S4YO1S4Z!zu+[O2S4\!u$$Z!zu&]O2S4^!u''^!zu+_O2S4`!zu&aO1S4bO1S4c!#Mr/!s?%d!s:1`O1S4e!s:1^O1S4f!s:1\O1S4g!s:1!u'$h!#Nj639Q4h!#N[$4W!zu%iQ4g!ze$XQ4[!zE%f!s6$\Q4]!s6%e!zu$^Q4_!s6%d!zu$`!zu+c!zu$a!zu%j!zu'b!zu/k!zu&b!zuVk!#N[~3=!#;_,=!zu0l!xy1lO1S4mO1S4n!zu1n!zu+o!xp'o!zu5p!#MXa3!#8e,3!#8e+S4qO2S4r!tz1rO1S4sO1S4t!zu+uO2S4v!u$$t!zu&wO2S4x!u''x!zu+yO2S4z!zu&{O1S4|O1S4}!#E}/!s?%~!s:1zO1S50!s:1xO1S51!s:1vO1S52!s:1rO1S53!#Fu953!#Fu$4q!zu$54Q52!ze$rQ4u!yc$51!s6$vQ4w!s6%0!zu$xQ4!#Vr$4~!zu$z!zu+}!zu${!zu$55!zu'|!zu-56!zu&|!zuU56!#LiV3]!xT-]!xT,57O2S5!#>>058O1S59O1S5!#>>&S5;O2S5<Q1_Q5!#>D$S5=O2S5>!xT&5>!xT'5?O2S5@!xT%5AO1S5BO1S5C!w\0!s?%D!s:1@O1S5E!s:1>O1S5F!s:1<O1S5G!s:1!u'$H!xT;H!xT%57!xT%IQ5GQ2cQ58Q5;!xD%F!s6$<Q5=!s6%EQ2eQ5>Q5?!s6%DQ2fQ!uM&O6Q5CQ2g!u<$O6S5J!xT&5B!xT/K!xT%!s;/!xTLK!xT6!#LFv3!#bZ,3t!#4V-5L!y+1LO1S5MO1S5N!#4V/5N!#4V&5O!x{'O!#4V35P!#L$~!#L$73!$$$,3!$$$/5Q!uQ1QO1S5RO1S5S!uQ1S!uQ+T!uQ'T!uQ5U!#Kb~!#Kb80!#?R,0!uQ0V!uQ1VO1S5WO1S5X!uQ1X!uQ+Y!uQ'Y!uQ5Z!#Kb?!uQjt!tO&1t!tO5[!tO:2!#M3%!$#Y[2<Q1bQ2=!t?3\!x;?!#{k_2F!t@$G!t@3]!#MFS2!|w$2P!#6o%^O2S5_!#6o%`O1S5aO1S5b!#K;/!s?%c!s:1_O1S5d!s:,!#v2%dQ5dQ2eQ2OQ5^!#5E$cQ2fQ!t3&O6Q5bQ2g!sz$O6S5e!#5U&a!#5U-f!#5U%a!#5UUf!#Jqp2n!vO$o!wA3g!#IjS2v!sp$w!wA&hO2S5i!wA&jO1S5kO1S5l!#G_/!s?%m!s:1iO1S5n!s:,!#ok$3:Q5n!wA$vQ5h!w1%m!wA$i!wA+l!wA$j!wA%o!wA'k!wA/p!wA&k!wAVp!#G=p3?Q1bQ3@!wA3q!#F6S3G!sp$H!wA&rO2S5s!wA&tO1S5uO1S5v!#>U0!s?$w!s:1sO1S5x!s:,!#jE$3ZQ5xQ2eQ3GQ5r!w1%w!wA$s!wA+v!wA$t!wA%y!wA'u!wA/z!wA&u!wAVz!#CaH3`!v#$a!v#&{O2S5|!v#&}O1S5~O1S6!#GT0!s?$6!#GT05|O1S6!#GT,!#gC$3qQ62!v#$`Q5!#vF$61!v#$|!v#'60!v#$}!v#$63!v#'~!v#-64!v#&~!v#U64!#A4{3!}v$3w!zM265!#@,~!#@,%3}!tJ$~!tJ36!#>~~!#>~%43Q1bQ44!tJ3!#b[{48!t?$9!t?38!#;4S4>!sp$?!{U%69O2S6:!{U%6;O1S6<O1S6=!#:x/!s?%>!s:1:O1S6?!s:,!#_i$4OQ6?Q2eQ4>Q69!{E%>Q2fQ!t3&O6Q6=Q2g!sz$O6S6@!{U&6!#co,S6A!{U%!s;/!{ULA!#;4p4R!vO$S!wA3B!#;4S4X!sp$Y!wA&CO2S6D!wA&EO1S6FO1S6G!#:x/!s?%H!s:1DO1S6I!s:,!#\5$4iQ6I!wA$XQ6!#cR$6H!wA$D!wA+G!wA$E!wA%!#M~&6F!wA/!#M~%!s;/!wALK!#;4p4l!vO$m!wA3L!#;4S4r!sp$s!wA&MO2S6N!wA&OO1S6PO1S6Q!#7w/!s?%R!s:1NO1S6S!s:,!#XY$54Q6S!wA$rQ6M!w1%R!wA$N!wA+Q!wA$O!wA%T!wA'!#O/,S6U!wA&P!wAVU!#;4H58Q1bQ5!#3O$S6VO2S6!$>n%6XO1S6YO1S6Z!uk1!s?$[!s:1WO1S6\!v#-H!v#$IQ6\Q2eQ58Q6V!uo%[!v#$!$<j'6Z!v#$!$<e$6]!v#'!$<e-6^!v#&!$<`U6^!#;4{5L!vZ$M!zM3_!#;4~!#;4%5Q!tJ$R!tJ3`!#;4~!#;4%5V!tJ$W!tJ3a!#;4?!#R,i!$>L$r!tJ3b!tJ:2!tJo!$b7$}!#V,&|!#Uc/1|O1O1S6c!#U`/6c!#U`%Q1|!$Ph16d!uA$\Q6dO!#TH26e!uF:1!#>x%!$ZPO26Q!$^w'!w[0!$UmS2@!sp5!#TjX2J!sp5!#@4'h!sjJY!t\:!#=vR2r!so5!#=N&3;!sjI31!uG:!#;8R3C!so5!#:h&3[!sjJQ!uG:eQ3r!siJj!si;!|\]3z!vB;!sz]42!xs;!sz^7!|?:!#I&R4<!{L=4P!sjJH!{Lj4V!{L=4j!sjJb!{Lj4p!{L=55!sjJ|!{L<5J!siI5B!{Lu5P!{Lu5U!{Lu5Z!{L;!sz^[!sz5!#gtW5\!ug:!#9`S5]!}:=5e!sjJa!}:j5g!}:=5o!sjJk!}:j5q!}:>y!sjJu!}:<63!siJ~!}:u65!}:u66!}:u6!#9`j68!{L=6@!sjJ<!{Lj6B!{L=6!#7@I6F!{Lj6L!{L=6T!sjJP!{L=]!siJY!{Lv_!{Lv`!{Lva!{L;!sz^!#?p5!#OTb6e!sz51!szU6Q1kQ1f!t'21mQ1!#O=2!sI3!tN-!#P<0!t\'0O1O3S6feQ6f!#:Z:g01ke!sP%!s[-ei221spB0122o").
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
