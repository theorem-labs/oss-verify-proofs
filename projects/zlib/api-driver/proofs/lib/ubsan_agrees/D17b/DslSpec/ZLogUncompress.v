(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts InflateLeave DeflateState Deflate.
Import -(notations) ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader InflateHead HarnessFacts InflateLeave DeflateState Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require Import ZLogCompress.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZLogUncompress () := KReplay.lz_vm "#$S3I47Corelib4Init9Datatypes3nat00!sE<4list00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees7DslSpec7ZHooksD3zev00I:!spU8ZlibSpec6zmodel<InflateState=i!s3%_state00C!t/f6ZIface3arr!v8,7Numbers7BinNums1Z!t;i!uD2s_window_blk!w]<6option!tOi4Prog3!t=55Logic2eq!w|i!t5$1M!z'?prod!z'i6zghost!x}p5sbind!swn2SM!stn4sretK!yHC1!t@n6zallocC!wvgh!s,$!sqhreq_z!tdh2G!yVqhl32K!#3W>!sD>8positive03!#3|s8is_wbits!t$t;iset!#5$%!t't?!t'-_blk!t/t:iarr_u8_of!w}@1!},D2!#5K<bool00C56Stdlib6ZArith6BinInt1Z3leb!x_ysize!tE=eq!tEu:!ww%have!t&{next!t&{!vO$!~nm8arr_bli!t~u9!#?+'!xN=subC!zR<negb!#8wnwrap32!{J>t!{Jz!x}x!t$$!{'$!uG<ad!#>gW4D17b!#9|&<ZLogCompress2ghK!u>f!#Bc&!#4`<!#Bc$!#>eg<HarnessFacts7uw_core!#Gw=N!#C5X!vS?r!u>t8uw_freshK!#Mi?2K!#Mi@2!u`revC!#I468eq_ind_!u~u;!x>&_run!#BJ^9ZLog!sx$9sb!ty$unK!#KO:1!vTq9!#F?$_gh!v=g7!#3&%<update!#7#$!#RNs2iw!|5f>ZLogUnc!v#&3JST!#5}s3w_s!#Pa9x!#Pah!#Lh&ZRe!#Wk4!t:%3and!#Olh;!uR&Head;inf_leave_h!uY9or!wlvRWI!#=J;:!#E@$_map!sJ<3fst!#=mm5zr_rc!swn;Z_MEM_ERROR!|Gt5icall!#\pu5iregs00K!~Iw1!}Mt9iset_!#OTw!t%%hold!t%t7ir!t#}!v'sLeave5cRest!#H2<andb!#Do;4lan!ubws_wrap!t#t!#M7$total!~mn6wrap64!t|t8is!tzm!t$06ir_out!#<9vr!s{t<ic_avail!u%{c!#]dF2!zKzchec!#[Xg!#>6&ArmsBUPDATE_CHECK_bytes!z\x!u3l!|X&9arr_slic!#Ynt9ic_outbuf!t%t?ic!#3]'!zbx>!t//in!t-t;ic!t'}5ir!u&{!~t%!t'v<!v/+!x=w;ic_next!t'{set_adler!#H/<or!#]_t7is_mod!}qu3BAD!zUuCHECK!#4jm8Z_FINISH!#3fzdata_type!x$x!#H7w7is_las!{Lu4TYPE!s|uLEN_!z$vOPY!s}u=zret_of_ical!#DQxre!#T5n4Z_O!}#o;Z_BUF!#T4$!uut!#P1$!#4}xME!$&-g4Prog5mbind!#87<s!#N]u;is_self_blk!#GaF1!#3^whead!#fO^8ZInfKeep5g!xU$!#^]66eq_sym!sB<ind!#g&9x!#ny3!#`v,1C;!u-U!#_X>5Ghost;JST_!#ie%!t0y9JST!#Ik%!t-}!#RQ$!t-x8JST!#;0$!t,}hol!y':or!xh{7wb!#\d$!t+|!vS~wb!xa~!t,$!zp~:wb!}%~ost<!~3&!#wr6!yn,2!#3Xy!uT%!tJ$!#mV74True!#o995False00K!s_=1!#6X79!s_$_in!{6{JST_MEM!|<}mode!z-|its!~K~!t/&!~N};!t/%!~Q~!t0&!~T~?!#|%-!#},i!#@o0RESTOR!#LQoLeave:!t#&_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation HK := (hooksD req_zc G0).

(** the two requests *)
Definition RSI : Z := req_zc 1 SIZEOF_inflate_state.
Definition RWI : Z := req_zc (shl32 1 15) 1.
Lemma req_RSI : 1 <= RSI <= LIBREQ_MAX.  Proof. vm_compute. split; discriminate. Qed.
Lemma req_RWI : 1 <= RWI <= LIBREQ_MAX.  Proof. vm_compute. split; discriminate. Qed.

(** what the calls keep of an inflate state (besides the window block, tracked by the log bookkeeping): its own block id,
    wbits = 15, no header struct, a legal mode *)
Definition JST (b0 : N) (s : inflate_state) : Prop := is_self_blk s = b0 /\ is_wbits s = 15 /\ is_head s = 0 /\ gmode s.

Lemma JST_ibk : forall b0 s s', ibk s' = ibk s -> gmode s' -> JST b0 s -> JST b0 s'.
Proof.
  intros b0 s s' E G' (A & B & C & D). unfold ibk in E. injection E as E1 E2 E3 E4.
  unfold JST. rewrite E1, E3, E4. auto.
Qed.
Lemma JST_wbnz : forall b0 s, JST b0 s -> wbnz s.
Proof. intros b0 s (_ & B & _). unfold wbnz. rewrite B. reflexivity. Qed.

Section Ghost.
  Variables (t sc : Z) (cf : list Z).
  #[local] Abbreviation GH := (gh t sc cf).
  #[local] Abbreviation DEN := (den t sc cf).
  #[local] Abbreviation GR := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZLogCompress.gr t sc cf).
  #[local] Abbreviation EV := (ev t sc cf).
  #[local] Abbreviation TK := (tk t).

  (* ------------------------------------------------------------------- *)
  (** *** inflateInit2_ with windowBits = DEF_WBITS: one call *)
  (* ------------------------------------------------------------------- *)
  Lemma inflateInit2_gh : forall i L zc,
    inflateInit2_m ivar_16 HK zc DEF_WBITS (GH i L)
    = Prog.MRet (match GR i with
                 | Some (b, g) => let '(s, z) := iinit_state ivar_16 g b (zs_set_msg MSG_NULL (zc_strm zc)) in (Some s, zret0 z Z_OK)
                 | None => (None, zret0 (zs_set_msg MSG_NULL (zc_strm zc)) Z_MEM_ERROR)
                 end, GH (S i) (EV i RSI :: L)).
  Proof.
    intros i L zc. unfold inflateInit2_m. rewrite (sbind_run _ _ _ _ _ (zalloc_gh t sc cf i L 1 SIZEOF_inflate_state)).
    fold RSI. destruct (GR i) as [[b g]|]; [| reflexivity].
    change (iset_mode (iset_window (iset_window_blk (is_of_oracle (iv_lay ivar_16) g b) None) (arr_make 0 0)) HEAD)
      with (iinit_pre ivar_16 g b).
    rewrite (sbind_run _ _ _ _ _ (inflateReset2_pre ivar_16 HK g b _ (GH (S i) (EV i RSI :: L)))).
    cbn [Z.eqb Z_OK negb]. unfold sret. destruct (iinit_state _ _ _ _); reflexivity.
  Qed.

  (** the fresh stream's frame facts *)
  Lemma iinit_JST : forall g b z, JST b (fst (iinit_state ivar_16 g b z)) /\ is_window_blk (fst (iinit_state ivar_16 g b z)) = None.
  Proof.
    intros g b z. unfold JST, gmode, pmode.
    repeat split; reflexivity.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** state facts: the setters the leave path applies keep [JST]; which touch the window block *)
  (* ------------------------------------------------------------------- *)
  Ltac jst_set := intros; unfold JST, gmode, pmode in *; match goal with s : inflate_state |- _ => destruct s end; cbn in *; tauto.
  Lemma JST_total b0 s v : JST b0 s -> JST b0 (iset_total s v).  Proof. jst_set. Qed.
  Lemma JST_check b0 s v : JST b0 s -> JST b0 (iset_check s v).  Proof. jst_set. Qed.
  Lemma JST_hold b0 s v : JST b0 s -> JST b0 (iset_hold s v).  Proof. jst_set. Qed.
  Lemma JST_bits b0 s v : JST b0 s -> JST b0 (iset_bits s v).  Proof. jst_set. Qed.
  Lemma JST_wsize b0 s v : JST b0 s -> JST b0 (iset_wsize s v).  Proof. jst_set. Qed.
  Lemma JST_whave b0 s v : JST b0 s -> JST b0 (iset_whave s v).  Proof. jst_set. Qed.
  Lemma JST_wnext b0 s v : JST b0 s -> JST b0 (iset_wnext s v).  Proof. jst_set. Qed.
  Lemma JST_window b0 s v : JST b0 s -> JST b0 (iset_window s v).  Proof. jst_set. Qed.
  Lemma JST_window_blk b0 s v : JST b0 s -> JST b0 (iset_window_blk s v).  Proof. jst_set. Qed.
  Lemma JST_MEM b0 s : JST b0 s -> JST b0 (iset_mode s MEM).
  Proof. intros (A & B & C & D). unfold JST, gmode, pmode in *. destruct s; cbn in *. repeat split; try assumption; try reflexivity. Qed.
  Lemma JST_TYPEDO b0 s : JST b0 s -> JST b0 (iset_mode s TYPEDO).
  Proof. intros (A & B & C & D). unfold JST, gmode, pmode in *. destruct s; cbn in *. repeat split; try assumption; try reflexivity. Qed.
  Lemma JST_uw_core b0 s src e c : JST b0 s -> JST b0 (uw_core s src e c).
  Proof.
    intros J. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & ->).
    apply JST_whave, JST_wnext, JST_window, JST_wsize. exact J.
  Qed.
  Lemma JST_uw_fresh b0 s b g : JST b0 s -> JST b0 (uw_fresh s b g).
  Proof. intros J. unfold uw_fresh. apply JST_window, JST_window_blk. exact J. Qed.

  Ltac wb_set := intros; match goal with s : inflate_state |- _ => destruct s end; reflexivity.
  Lemma wb_total s v : is_window_blk (iset_total s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_check s v : is_window_blk (iset_check s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_hold s v : is_window_blk (iset_hold s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_bits s v : is_window_blk (iset_bits s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_mode s v : is_window_blk (iset_mode s v) = is_window_blk s.  Proof. wb_set. Qed.
  Lemma wb_uw_core s src e c : is_window_blk (uw_core s src e c) = is_window_blk s.
  Proof. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & ->). destruct s; reflexivity. Qed.
  Lemma wb_uw_fresh s b g : is_window_blk (uw_fresh s b g) = Some b.
  Proof. unfold uw_fresh. destruct s; reflexivity. Qed.
  Lemma wbits_total s v : is_wbits (iset_total s v) = is_wbits s.  Proof. wb_set. Qed.
  Lemma wbits_check s v : is_wbits (iset_check s v) = is_wbits s.  Proof. wb_set. Qed.
  Lemma wbits_hold s v : is_wbits (iset_hold s v) = is_wbits s.  Proof. wb_set. Qed.
  Lemma wbits_bits s v : is_wbits (iset_bits s v) = is_wbits s.  Proof. wb_set. Qed.

  (* ------------------------------------------------------------------- *)
  (** *** updatewindow and the leave path under the ghost hooks *)
  (* ------------------------------------------------------------------- *)
  Lemma updatewindow_gh : forall i L s src e c,
    updatewindow HK s src e c (GH i L)
    = match is_window_blk s with
      | Some _ => Prog.MRet (Some (uw_core s src e c), GH i L)
      | None => Prog.MRet (match GR i with
                           | Some (b, g) => Some (uw_core (uw_fresh s b g) src e c)
                           | None => None
                           end, GH (S i) (EV i (req_zc (shl32 1 (is_wbits s)) 1) :: L))
      end.
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZLogUncompress ()) [] "#$#Hp%1p%2p'2g0000g000Og000oS10O1g0029S11g003Zg004iS12Q12g005GS13f3!sJ$6fS14g007HS15O1Q14Q15g008US16g008og00:<S17!sA$1!s[$:\S18O2S19O1S1:g00;iS1;Q18!sK'!s-05g00=:!sD-O2S1<f0g00>HS1=!s@-g00?XS1>Q11f6O2S1?O3S1@Q!t',7Q15Q!u@$pB1000O2S1AO1S1B!sj-@:S1CQ18g00ALg00BWS1Dg00CbO2S1Eg00DiS1Fg00F:S1Gg00FXS1H!sb$G=S1If5!tt%JQ1GQ1HO1O4Q1BQ!tz0!s-$A!s4'f0!tj5!sB/>Q!wR$HWS1Kg00J4S1Lf9!s>$5f!t:$MO2g00KUS1N!v:$M1S1OQ1F!tQ'Q1If9O1O2O3O2O2i201pi211bi221gn2001120000120121122g00MOS1P!tS$i231rn101123000210!sT$S1QO3pB0123O5i241x!sJ%4!sJ'10!x<11Q!x&&N1S1RQ1<g00NQS1Sg00NnS1TQ1R!ub%PHS1UQ1Tf0O1Q1O!uU$PeS1Vg00RAS1Wg00S]S1Xf0!u]20!u]$2!s[$!s'$f0n010!s#$!uY$S1YO1S1Zf4O2!w\3>!tr$VQ1WQ1KQ1Yg00U9S1[!{c%VMS1\Q!se%]Q1Of6g00WhS1^f5Q1ZO2Q1ZO!z9$_!tM&TQ1_!t^%O3Q!uh'XES1`Q1Ug00XcS1aQ1^f4!sD$2g00Z5S1bf4Q!s>$Q1Zg00ZRS1c!tF&dO2O1S1eO2f4Q1e!uQ3f!sE%g!tN$O1!uVBKQ1YQ!uT$Q1]Q1df6Q1^f5!v8%f!uA%h!sG'\Q1h!wS$!sL&Q1gO2Q1g!sM%i!s5&TQ1i!uh,!tL7R!s+$bg00[lS1j!s7'UQ1c!tf$hQ1ag00]FS1k!s:$!tD$!uO$O2S1lO1!t4$lO1O2!sW$l!w3&l!v'-101S1mO1S1n!sT$m!sT%VQ1m!vx$kQ1n!s{+Q1m!sa1O2O3!s81!t%3o!uR3!|7%O3S1pi252soi261s!{v%5!{v$112600!|=$5g00]cS1qp,1tp,2scp,2cff7f6O5O6!#5P$Q1:!|:$_4S1rQ19g00`AS1s!tB,8!~y+`aS1tf6f5f4f3O!x,$!t&38f7O5S1u!sD%rQ19Q!sr24Q17g00b:S1v!#5}2w!#5x,bXS1x!u03O4S1yQ17Q!sb1!#4u2Q1tg00ciS1zf8f1f0O3S1{f7f6f5O4O2!#496!v{'!#3c1!t+$!u\2g00eCS1|f7!tx$ebS1}Q10g00fBS1~!u'3Q1DQ!#7N,2O5f6O3O5S20O4O2S21!#5#4O3f0!#:6$gSS22Q1:!~7%Q1SQ!#4o&!{4$Tf6!#4j%!}$'Xf6!#4[16!{:$23!#4^/6!~3224O1S25f3!#4^B24!}b,!s[%6Q1Of5!#3g$25O2Q25!}e$27!#4O'27!#4O0Q1`!u5$aQ1^f!s:%2Q1bf3!#4@%25Q1c!t,&8O2O1S29O2f3Q29!u-3:!sE%;!#4;J!u6+26Q28!u-&f3O2S2<Q2:!u0%=!uZ-=!#4>$!uW';O2Q2;!sM%>!s5%1TQ2>!#4>GQ!#4942=!#32&c!t:%!uH%O2S2?!#44$2?!#44&2?!vp%2?!#3112@O1S2A!sT$@!#44&2@!t$&2A!s{+Q2@!#44PQ1uO1!z>$6Q1:f0!~49!}+&!|q%f4!~{99f8O!}6$O3i271mpB0127g00h1S2BQ18!#3b&Q1uO6Q!#C69@!s91Q1<f0!|'-Zf5!{$C!#:,/Of7Q1^f6!#<I/2C!zx,C!zx>5!zx,5Q1eO2!s,$!z`3D!z`%E!#;uY!tn%!uM$2D!tm%F!z]-F!z]%!u<&2EO2Q2E!sM%G!s5%1TQ2G!z]\F!z]-FO1Q!uE%O2S2H!z]&H!z]+H!z]&H!z]3IO1S2J!sT$I!z]+I!z]'J!s{+Q2I!z]Sp!#;E:S2K!y_$g00iNS2L!ya7!sI$Q1?Q1ug00j^S2M!{R$!{J7?Q!#:v$O2O8O6!t2$1f0O1Q!#7F%!zL&!s/$!#:h'Q!#:c36O4S2N!#:cFzf7!#:[$!#:PRS2O!{x02!{xR4!#7<%!{x/P!{x,P!{x>2!{x,2!{x%2!{x6Q!{x%R!{xZ!tn%!uM$2Q!tm%S!{x-S!{x%!u<&2RO2Q2R!sM%T!s5%1TQ2T!{x\S!{x-SO1Q!uE%O2S2U!{x&U!{x+U!{x&U!{x3VO1S2W!sT$V!{x+V!{x'W!s{+Q2V!{xf!#733Q1|!#>x$}Q10Q!#@C36Q1D!#?+14!uY%X!#@W/5!#@W$YO!#8q/21!#Np%7Q2N!{v%O1S2Z!|%'6!|>=!#Q\%!|$D9!#C]%2[!|'U\Q1o!vDM8!vD=8Q1DQ23!v007!v0%]O1!#F~;!ucRtQ2[f8f7f6!#F:U2]!#<_$f0!tF$!t<5!wR2!wBG:!wB'^!t]9S2_!#4,/6!#4,Q8Q1^f7!#4,0`!#4,+`!#4,=6!#4,+6!#4,$6!#4,5a!#4,$b!#4,Y!tn%!uM$2a!tm%c!#4,,c!#4,$!u<&2bO2Q2b!sM%d!s5%1TQ2d!#4,[c!#4,,cO1Q!uE%O2S2e!#4,%e!#4,'e!#4,%e!#4,2fO1S2g!sT$f!#4,'f!#4,&g!s{+Q2f!#4,z:!|g=:!#4,48!uY%h!|{09!|{%i!|{;!|kH^f9f8f7!|k<2i!|Q,!st12B!t4$zf;!{x'jf:f9f8!uf8=!uf==!uf5;!w\%!uc-<!uc%k!#?b%2!#?h%1f0O2i281ni291z!u9+!~`$128129!sP$0!#@:$!#@n<!#3J$Q!#QL$O2S2li2:1o!x<%:01!x<%000pB212:!#Hn:!s<%!#cs'Q1C!s7$EQ!#91,4S2m!#c5e!}R$Lf8Q1MO2Q1Nf0Q1OQ2h!#b^$!#6$D!#bE-!#bB&S2nO5S2o!uO1!#K+43!#5'Q!#PM%!#5'/p!#5'+pO!#R~JeO2!s,$!#5'2q!#5'$r!#5'Y5Q2<Q2q!tg%s!#4},sO!#R]/rO2Q2r!sM%t!s5%1TQ2t!#4}[s!#4},sO1Q!u?%O2S2uO!#4}$u!#4}'u!#4}%u!#4}2vO1S2w!sT$v!#4}'v!#4}&w!s{+Q2v!#J~mx!#RB46f5O5S2yO6Q!#K852oQ2xQ2yQ2OQ2Y!#JW&!{k=Q!#JG%!{lG7!{l1!#3T0!#Yu$!{}VQ2YO4S2z!#UXC!#Lc0!#`3G{!#@\T!#4J$!#E3,!#E'2!ti7Q!#A<%!sD82\!#AZJ!#9W9!wbG:!wb?:!wbB!#9v$!u39_!#:<>!#89<!ti$2jO2Q2k!#8<$!#9I4!#9?/1!#9?4l!#8g<!vN$2z!u%9O!yi$O2O3e!#8{42mQ2nQ!|M+!s?5!xb$Yg00k8!}05!#9Y-7O8O6O8O6!tu2101!tu/g00lP!#:?$f3f2f!x$$!~335f4O5O!#yW$5!vs$3f3O1!#^I@4!sv%!x&$2yO!#j/>!#V+=5O4!#@UH1zf6!#?l$!#kf+!#i^aQ1|f5O!#@C;5!#@C43!#@C34O3!#a&$!#iZ6ei2;1c!yk$;i2<1e!s1$<i2=3sr!s>%=!s+$6i2>1L!s1$>i2?1i!s1$?o").
Qed.

  (** the leave path: keeps [JST]; allocates at most the window, and only when there is none yet *)
  Lemma inf_leave_h_post : forall flush w i L b0, JST b0 (w_s w) ->
    exists s' zr i' L', inf_leave_h HK flush w (GH i L) = Prog.MRet ((s', zr), GH i' L') /\ JST b0 s' /\
      ((i' = i /\ L' = L /\ is_window_blk s' = is_window_blk (w_s w))
       \/ (is_window_blk (w_s w) = None /\ i' = S i /\ L' = EV i RWI :: L
           /\ is_window_blk s' = option_map fst (GR i)
           /\ (GR i = None -> zr_rc zr = Z_MEM_ERROR))).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ZLogUncompress ()) [] "#,I~p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g004iS10g00miS11Q11g0000S12g000OS13g000oS14O1g00b:S15g00o?S16f0g010SS17f3O1O2g011hS18g0029S19Q19Q18g012BS1:Q1:Q18Q12!s%$8Q13Q14O1!s-'g013TS1;g008US1<g008oS1=g00:<S1>Q1>!sv$:O2S1?g00:\S1@O2S1AO1S1Bg013oS1CQ1@g00ALg00BWS1Dg00CbO2S1Ef:f8g00]cS1Fp,1tp,2scp,2cff7f6O5S1GO5g00_4S1HQ1Ag00`AS1IQ1?Q1@Q1I!tN%f3f2O4Q!sj41f0O5S1JO4O2S1KO3Q1;Q16f5f3O2S1Lg015KS1M!s=$<Q12f1f7O3S1N!s8'!v#%f0f6O3S1OQ!u{$6fS1Pg007HS1Q!wJ$5GS1Rf3O1Q1RQ17f8O1O1S1SO3O2O2!ss'PQ1QO1Q1Sg00MOS1T!s6$!td&!tM%g00eCS1Uf7O1O3S1V!tW3g00ebS1WQ14g00fBS1X!vW3g015eS1YO5f6O3O3S1Z!tP3!tz$g0179S1[!x5$5Q10Q10pB1000O2S1\Q15g017]S1]!sE6^g00bXS1_!tL3O4S1`O4S1aO3!tB'\O1S1bQ1`Q1T!s4&cO3S1d!sG$0g018:S1e!tc&9KS1fO3S1g!t='O2O2S1h!s/%O2i202L'pB0120O2i212i!s4%1O2i222zr!s4$!sP$32s!sB%3O2!su%i242b0pB1124i251L!s1$5i261i!s1$6f0Q19g01:bS1ig01<;!|-$!|''5Q1!sI$7g01=TS1jf5f4f3O!}#&0gSS1kQ11Q1jg01>jS1lg01@ES1mf6g01A`S1nf4!}U&C9S1o!s4%S1pg01DRS1qf5f!zr$rf4O3!sr$8Q!}t'Q!}oD!x]'B!}X'ig00=:S1s!|D$?O2S1tg00N1S1u!sJ+O2S1vg01EiS1wg00XES1xg00PHS1yg01FGS1zg01FeS1{g01H>S1|Q17f!#31$IZS1}g00]FS1~g01JlS20!sE&!|3$XcS21g00WhS22g01LFS23g01M^S24!sL'1O3S25g01PQS26!s<%O2O1S27O2!vC$28!st$F:S29g01QfS2:Q2:g00FXS2;!}0$2<O1S2=!wU$M1S2>O2O1Q1xQ1yQ27Q!s6%O2!#3G&ig01RKS2?Q28g01SgS2@!s1%UJS2AQ!tA%1VdS2B!zn%X9S2Cg01YTS2Dg01[5S2EQ!u#%Q1}Q!ux$\US2F!s;&O1Q21Q!un$^2S2GQ!ui-_IS2HQ!ud/!ua'I!sr+`fS2JQ2IO1Q!v$,KO!sy&bDS2LQ!s6%7O2Q27O4O3S2M!yy$caS2NQ2KQ2MO2O4!ul+Q28Q2KO4n010!s#$20101g00;iS2O!yA$PQ19O1Q1?Q1uQ!yU&!s:%O2S2Pg01e>S2Q!vy%g00NnS2Rf!ud$!w&$S2SQ1w!s%$!wC%1Q22Q23Q24f6!v4%5Q26!s2%!sW%T!sa&g00Z5S2Ug01e[S2Vf!vK%g4S2WO2S2XO2Q2QQ2UQ!sB+hIS2YO2S2Z!t=%fBg01i`S2[O2S2\!t0$2!y'$lPS2]!uD$Ef1Q!x9$k4S2^f0Q1~!s%%g01lUS2_!uD$1uQ10!u\'1mnS2`!u\-Q29Q!zC$!s%'<!uE$!zH$aO1S2bQ2>!w+-000O2!sz'y!u6,oGS2cO2!su'!sa$dO1S2e!sf=2Q!si/20]S2fO2!s:023S2gO2!t#,d!ti%h!s|6O2S2iO1S2jQ2LQ!s1%kQ2TO6g00>HS2l!xr-g00?XS2mQ19f1O2O3S2n!yc00!yX,P!z2$tf0Q!si&?!#=U+0g023JS2oQ2^f2!wH+Q2_!#<B$!wC,Q2`!s9$!w>'!vwD!sS$!vr$!vbG!sT$!v],!s5$!vX&!vK;p!t='w!sm$w!{L-!~C$8!{L%!~>$8!{L'!u6$!{v38!{v-!sP1!sR$fDQ!{-%q!s5$g024iS2r!s`+S2sg026AS2t!{K%27QS2uQ2s!u,44O3!wL5g028hS2vf2g02:CS2wO2Q!wY%1!wY02!wY52!wYO2!wYP2!wY12!wYDQ1f!uY%S2xi272soi281sn10112700021112801pB0127O5i291xi2:1cn200112900012112812:!#E+48f7O5S2yO1Q!#E&,6f3O2S2zQ!#D}08O3S2{!#D}37O3S2|!#Br4!#Dn$Q1jf;f:f9O3!xH%}!#Dw72}Q!#Dr6Q1U!y$$3S2~!tG3Q1WQ14Q!#Dc38Q1YO5f7O3O3S30!#D^7Q1[Q1\Q15Q1^Q!#D#38O4S31O4S32!#D#%bQ31Q1cO3Q!#CP&S33!#CS%34!#CS&!#CM&!#CG&!#CA&!#C;+0126!#98+1zQ1{Q1|Q1p!#;c$Q20Q1pO1!|Z+f4!|U%1r!#9I%35!#<B&Q2=O2Q!#>M/35!#>M,u!s%$!#BI`Q1t!sl$vf!#<X-?!u%$lQ1mf<Q1nf:!t?%o!s/%S36!uC,36!uC/:!uC&qf;f:O2S37!uL'8!#>E%39Q2@Q39Q2AQ39O1Q2B!|P$CQ2DQ2EQ37!t&'FQ37!t&,G!t&%HQ!sy,:!sy';!sY'JQ3;O1Q!t;,<O!sd%LQ!s1$38O2Q38!|~$3=O2S3>Q2NQ3<Q!s4%?!#?V-39Q3<!#?V2Q!#?Q62PQ2QQ!#>{9f<!v2+=f<O2S3@!u7'A!x;$S3BO1Q!#>`'!#>L&C!#6?$3C!#>G&Q!#>B-jQ2kQ3AO6Q!#:cYQ2oQ!#8]?f>!w6%1qf?f!tu$D!u-'E!#8`3!sS%5Q!sJ,F!#8Z,E!uA$!sX&r!sR%t!uI%u!s7&!#5p0S3G!#8G&x!#5a<!#5WH9f8O5S3H!#5W07f3O2!#5T19!#4G+!#5Q'8!#O~+!#5N/f<O1!#S68!sA$!#5A;9!s:/!#5>B9!#5>$8O3!sZ,!#5;M9O4S3I!ve$!#58%I!#580!#5+&!#5;$J!#55Df!#;1$!{F%R!#3-/7Q1nf5!#3-&!s/$S3K!#3-,K!#3--5!{z+6f5O2S3L!yN'M!}q'NQ2@Q3NQ2AQ3N!#3-5L!#3-,L!#3--5!#3-%!sy&!sv'O!#3',OO1Q!t8,P!#3'+P!s?&Q3MO4O3O2S3QO!#>l'!~=/3M!#JS&3R!#IM$Q3QO1S3SQ2W!{B%QQ2UQ3SQ2YO2!~3&<!{p%1S3T!~3&!#7l_!#4;8f4!#31'!wi0=Q1nf;!wi'!s/$S3U!wi-U!wi/;!wi+<f;O2S3V!wi'W!vW'X!wi$X!wi$X!wi6V!wi-V!wi/;!wi&!sy+Y!sy'Z!wl-ZO1Q!t;,[!wl,[!s?&Q3W!#7q$\O2S3]!tH$^Q2NQ3[Q3\O!#Hj/Q3]O!#D82!s:%!#D9J!sT$S3^!#D=J3^!#D9'3^!#HhB3_O1!uR$_!uR%6Q!#L&/Q2mQ19Q3]O2O3!#:01!#8>M!v;$!wc%1qf>f=O2S3`!wl-`!wl/=!wl&`!wl'a!wR'b!wl-b!yK/!sY$5!sY-c!sY'dQ2@!zI,?Q1nf=!s@%eQ1o!s2'f!zL-fO1Q!sf%S3gO2S3h!z#$h!z#/3d!y+,d!sV&Q3c!y+%i!xp22?Q3hQ3iO2S3j!x{6j!x{PjO1S3k!x{Lk!x{,k!x{Dl!#=-53a!#<d'3c!#<K&!#Mu%Q2r!wA%!#<D-=!#<D4mO2S3n!v<%o!y<5Q2v!#37/>Q1nf<!w`%pQ1o!s2'q!wl-qO1Q3A!wl%rO2S3s!~s$s!wr$sO!~s5@!z,-@!z,/<!z,&!#AU't!yR'u!z,-u!t>+O2S3v!xm,v!s?&Q3A!uW%wO2S3xQ!#P$+!~x$vQ3w!~x3x!x{6x!x{PxO1S3y!x{Ly!x{,y!x{Dz!#P2+3{!#AD:!#A-4:f9O5S3|O6!#A--8!#A-5:!#A-59!#A-:=!#A-<=!#A-=:!#A-N:!#A-$9!#A-Y:O4S3}!#A--}!#A->~!#A-G1kQ1=Q1>!#6m+@O2S40O1S4!#6z$QQ41Q1!#AL08Q1nf6!zj$42Q1o!s2'3!|P,43!#6?-6O!#<d&7f6O2S44!{t&45!s,%!s;$7Q2@Q47Q2AQ47!|r544!|r,44!|r/!t,$HQ!s|,!#M@&49!|r,49O1Q!t>%O2S4:!|r+!s1$45O2Q45!zN$4;O2S4<O1S4=Q1HQ40Q1I!v@-!#:U$g00`aS4>!v809Q1nf7O!#?s%!s/$S4?!v5-?!v5/7!v5+8f7O2S4!#3'&4!~i'4B!v2$B!v2$B!v26!#3~,4!#3~/7!v2&!sy+C!sy'D!v2-DO1Q!t;,E!v2,E!s?&Q4!#3~$4FO2S4G!#?s+4EQ4F!#3y14G!#3y4!s:$!#3yK4GO1S4H!#3yJ4H!#3y'4H!#3yB4IO1!uR$I!uR%4O2!#3f46f5O5S4J!sD%!xj61P!}Z$!s7'!}\35O4S4K!#wu4!sX'f0!#A'%4>g00ciS4L!yW0;Q1nf9!yW'!#lR$4M!yW-M!yW/9!yW+:f9O2S4N!x\'O!xB'P!yW$P!yW$P!yW6N!yW-N!yW/9!yW&!sy+Q!sy'R!yW-RO1Q!t;,S!yW,S!s?&Q4O!yW%TO2S4Uf1f0O3!y]-SQ4T!y]3U!y]6U!y]PUO1S4V!y]LV!y],V!y]DWO1S4X!u[$!s1$Y!uY%2i2;1pi2<1bi2=1g!#Tv%;!#Tv&<12=Q1T!xt$!#;6$9!#;6&;00!zH4Q1Uf5O1!#9C:5Q1Dg00DiS4ZQ29Q2;O1g00G=S4[Q!#4j$\O2!s@'O2O5f4O3O5O4O2!tL2<01Q4!#z|Zg02;XS4]!|7$Af4!s-$!#I%%Q1]!|H-f0O3S4^Q3oQ!#>/6g02<g!sU4_O!#>H$;S4`O4!#>1$!#:yFi2>1m!s3$>Q1k!#<V,Q47O1S4a!s9,!#QZX!uh'!#;j'f4!#8y<Q4>Q3xQ2CQ3zO1S4bQ2L!s1&cQ3AO4S4d!#4;6;f:O5S4eO4O2S4f!#4>E3}!#4%GQ!#3|1@Q1nf>!#3|&!s/$S4g!#3|,gO1Q3F!~E'hQ2@Q4hQ2AQ4h!#3Z43D!#G3,DO1Q3E!s`'i!#3A,i!sz0j!#3A+j!s?&Q3F!#3A$kO2S4l!#3A3jQ4k!#3A2l!#3A5l!#3AOlO1S4m!#3AKm!#3A+m!#3ACnO1S4o!u[$!s1$p!uY%2!#32PS4q!#357:!#35<:Q1DQ!#30+Q4[Q3]!x^$!#3$-9!#3$>!}6R?1o!s3$?S4r!}933O1S4sQ!s?52O1S4t!s?4f8O1!s;'0Q4[!}{&!w|%!}vj!#Ia&!|u:!w9df4!w3/S4v!w6'S4w!w9j@1z!s3$@S4x!vJ-!w4$yQ!s:0!w/$z!s:/!w&%x!v@'Qg02=DS4{f8O1f!#Kx,!sR+29g02>aS4|Q!s%%!$1n$O1O1S4}!sW-g02?FS4~!s\%>O3g02@_S50f8!z6$2!s~'}Q4[!#gq$f!s:%QQ4{f:O1f5!tN2!{%$!t2/Q4~!#_e$>O3Q50!#a=$O2!s[0<!s[7<!s[-<!#5W$!t[-=!t[$0!sj,>!sj7?!sj-?O1O2g02Aj!sX&@!sX$f1O4i2A3_H0!wi$Ai2B1B!s1$Bf1f0!~a&!#37$12!s-%0i2C1H!sK$Ci2D2_!s2%D!sW6!s/&S51!u60!#yy$52g02BFS53!s@&!|Er>O1!#;BAjQ2CQ3lO!#aC$l!#]i$4S5!#HQ7<f;O5S55!#HQZ;O4S56!#;NWAQ1n!x1%Q1o!s/%S5!#wa'0Q5!#wa,3!xf%5Q1qf@f?O2S5!{6%1S59!#:t%5:Q2@Q5:Q2AQ5:!#;p458!#;p+58!t&,G!t&%HQ!sy,;!sy'<!#<1+5<O1Q!t;,=!#<1'!s1$59O2Q59O4O3S5>O2S5?!#<125=Q5>!#<115?!#<145?!#<1N5?O1S5@!#<1J5@!#<1'5@!#<1B5AO1S5B!u[$!s1$C!uY%2!#H=e;!#7s<;Q4vO5f:O3O5S5D!#7W:!#Fz,4^!#h~:4nQ3GO2S5EO!$1{7Q2v!|@$wO2S5FQ2oQ3lQ1fO2S5GO4S5HO3!#Ge4Q!#GQ+!#9'&1;Q16f9!#^Y5;!#^Y5:!#^Y:>!#^Y<!~W$!#^Y9;!#^YN;!#^Y$:O3S5I!#^\F56O4S5J!#^J'56Q1cO3S5K!#^M85L!#</D!#<&$Q1Rf9O!#^:%O1g00j^S5M!s6'f0O2S5N!tm2:!s?$3S5O!#5o%1!#|%2!sE%P!#K5l5!#6q@!#5+-BQ1nf@!#5+&!s/$S5Q!#5+,Q!#5+-@!#5+'Af@O2S5R!#41&S!#3o&TQ2@Q5TQ2AQ5T!#5+5R!#5+,R!#5+-@!#5+%!sy+U!sy'V!#5+,VO1Q!t;,W!#5++W!s?&Q5S!#5+$XO2S5Y!#4~,WQ5X!#4~2Y!#4~5Y!#4~OYO1S5Z!#4~KZ!#4~+Z!#4~C[O1!uR$[!uR%4S5\!#;[6?f>O5S5]O4O2S5^!#;^V>O4S5_!#;^WDQ1nfB!yX'!s/$S5`!yX-!#v`,3fB!yX+CfBO2S5a!x]'b!xC'c!yX$c!yX$c!yX6a!yX-a!yX/B!yX&!sy+d!sy'e!yX-eO1Q!t;,f!yX,f!s?&Q5b!yX%gO2S5h!#;^3fQ5g!y^3h!y^6h!y^PhO1S5i!y^Li!y^,i!y^Dj!y^&j!uX%!#;Xh>O!#;X;>!#7Y$=O3S5kO5S5l!#;[_!#}[1BfAO2S5m!xu-m!xu/A!xu&m!xu'n!x['o!xu-o!zT/!sY$5!sY-p!sY'q!#}[/CQ1nfA!{R'!s/$S5r!{R-rO1Q!sc,s!{&$!#xa/5q!z/,q!sS&Q5p!z/%tO!#}U35sQ5tO2S5u!yx6u!yxPuO1S5v!yxLv!yx,v!yxDw!t9'!#}U,5n!#}U'5pQ!$:z+H!$:z0!wB$!#}\-A!#}\35x!$LC:Q2vQ5Y!#AF%yQ2oQ5[!#AF%zO4S5{!#AFO<!#AF5>O3S5|!#AI3!{B$}!#?p4f5!#AG6f5!#AB;>!#NE$!$I@45kO3S6!$HyE5_O4S61!#@~+_!$Hd162!#@~/63!#V/FE1WpB112Ef1!#@C4=O!$0n$Qf0O2O3S64g02BbS65!#@PW1HQ1A!xB$!$le/Q5\!x@'!ys5U!ys,S!ys-G!ys1@!ys3@!ys466O2S67O4S68Q!#<3$!y&/=!y&6?O3S69!y&4>O3S6:!wt6!vI%5O2S6;!#GV76;!y6<?!y6$6<!#GUJ?!#6z$!tZ$=O3S6>!yXE!#>M3?O4S6?!$#6,6?!$#6=6@!ygCQ4dQ65!y%g4>Q5?Q5BQ!#OC%S6A!y:$A!y:7;!y:,9!y:-F!y:1?!y:3?!y:5BO2S6C!$t26>f=O5S6D!#W8&!u+86A!$to$JO4O2!#3u+Q6A!yr+!#3j$!#3Y2Q6AO1S6E!yY&4O2S6F!yY9F!yY,S6G!ss$~Q1;Q!#3I36EQ61O3Q!~u1!x1;Q2oQ3z!v|63t!v|%3BO2Q3C!vm+<!vm3<!vm5HO2S6I!y%$!xx_4lQ4oQ!#jH%S6JQ5EO4S6K!wl5=f<O5S6L!wl76K!w_3;Q6J!~S4!|[$M!~S4<O3S6!#OZ1Q6JO1S6O!w|&3O2S6P!w|9P!w|/Q!~Z2=!s=%R!~ZK=!~Z%!ta$SO3S6T!t=3O!~VA=O4S6UO4S6V!~Y,U!#SE$6W!s7$0Q1eQ6CO1Q1fO3!~l5!y^3f;!xU$!#8IS4Q3nO4S6XQ!#`|+!w|0X!#aT60O5S6Y!x;0:Q!#b%$!x;-<!vA%Z!x;4;O3S6[!x;254O1S6\!x;&2O2S6]!x;9]!x;/^!t>-Q1U!$R]$S6_!x;K<!x;%!ta$`O3S6a!t=3\!x;A<O4S6bO4S6c!x;,b!x;&d!x;,5E!x;Df:g02C<S6e!w}B4dQ6IO4Q!#z6%6fQ6f!wP+9Q4dO2S6g!wS0;!uY%h!v62:f:O3S6i!wS24dO1S6j!wS&1O2S6kO3S6lO2S6mO2S6n!vE3k!w\/o!tG-!#\y'S6p!tL3Q5IO3S6q!ss3jQ5JO3Q5K!v^,3n!v^8S6rO2S6sO2Q5MQ1BQ6fO2Q6eQ6gQ6sg02CWS6tf9Q3xQ4bQ4cQ3Ag02E9S6uf9Q3sQ3wg02FYS6vf9Q3qQ3rg02H9S6wf9Q!$E5'g02IXS6xf9!$ET'f8O4O4O4S6yO4O6g02K7S6zQ6nQ6r!tQ$hQ6m!te$2f;O2S6{!s<$iQ6l!s<$!u|'O2S6|!#w/13xO1S6}!s9,!v<+f0Q6]O3!yI$?S6~!s_3sO1S70Q!s?5qO1S71!s?6pO1S72!s?4f>O1Q6~f0Q72g02KQS73!$HI,O6Q71g02LoS74!vG,!s?%0g02NMS75!vp%O2O6S76Q6}g02OlS77!w@%!sS$6jg02QKS78!wk/O4O6!v~$3!w+%!s$%!#`LZ!#LA'!#ET%!#ER$!#B1DO2e!#agc5^!#T0I5j!#B=6d!#B=+b!#B=,I!#B=0B!#>N2B!#>N379!#OF?u!$KX'5w!$IP%S7:!#O@I!vhH!s/$Ei2F2bw!s2$Ff0!{A0Q1R!#lq$!#3P'7;Q3IQ1b!|>$bf0O2S7<!#6d%3}f0O3S7=!se$\!#6z'!s<%>!w~[!wo+1!#`[-f5!#`EWGQ1nfE!#Wq&!s/$S7!$D|,7!$D|/EO!#`E&FfEO2S7!$D%&7!$Cg&7BQ2@Q7BQ2AQ7!$D|57!$D|,7!$D|/!t&$HQ!sy,!$D|&7!$D|,7DO1Q!t;,!$D|+!s1$7AO2Q7!$D|$7FO2S7G!#`E27EQ7!$E&27!$E&57!$E&O7GO1S7!$E&K7!$E&+7!$E&C7IO1S7J!u[$!s1$K!uY%!#`KS@!#=E:f1!#_E5EfDO2S7!$gS,7!$gS/D!wu&!$hN&7!$g<&7N!wu-!$Cu,3!sY%5!sY-!$C[&7P!#_E/FQ1nfD!zR'!s/$S7!#nK,7QO1Q!sc,R!z&$R!z&/7!$hh+!s1$7OO2Q7!$DT$7SO!#_E37RQ7SO2S7T!xx6T!xxPTO1S7U!xxLU!xx,U!xxDV!#6}57M!#6}'7O!#6},K!#6}0!wB$!#6}-D!#6}4WO2S7XO4f0O4!#5l%8!yM>!$^32EQ1nfC!wZ%YQ1o!s2'Z!x$-Z!x~/CO!#3T&DfCO2S7[!y/'\!s,%]O2S7^Q2@Q7^!xS$^O!#3W4[!z`-[!z`/C!z`&!s|+_!yH'`!z`-`O1Q!t>%O2S7a!yN,a!s?&Q7\!yN%bO2S7c!$^U17aQ7b!#3V2c!y\6c!y\PcO1S7d!y\Ld!y\,d!y\De!#<'%!xU/!#<25!#l[6AO!#l[;A!#Kn$@O3S7fO5S7gO!$y-/?!#_#5AO!$#K4@O!$#K7!#<_+hO!#N14!sE&!sM/i!t7-!u1&!t<5Q7fO!$#1Df5!#^A+f5!#^@=7j!#?KDi2G1GpB112Gf1!t1$!#=L4!#f>&2mQ1\!#e2%7k!#>nd!#>^;5!#>^;HQ1nfF!#72&!s/$S7l!~0-l!~0/F!~0+GfFO2S7!#pX&7!#q3&7o!~,$o!~,$o!~,6!#r-,7!#r-/F!~,&!sy+!#pn&7q!~,-qO1Q!t;,r!~,,r!s?&Q7!$l5$7sO2S7t!#>^3rQ7s!~-3t!~-6t!~-PtO1S7u!~-Lu!~-,u!~-DvO1S7w!u[$!s1$x!uY%!#>^9!#>DA7v!#9Z6p!#9Z+n!#9Z,M!#9Z0!wh$!#9Z-F!#9Z4yO2S7z!#9ZO7G!#6r'7I!#4j\C!#4j<C!#4j$BO3S7{O5S7|!#4j0A!#4j5C!#4j5!sg$}Q!#4Q+!#443C!#448{O3S7~!#47C!~o&5O2S80!#k],80!#4C=81!#4CD!#4>%0!#488!#\A3AO4!tY%!wn$!sY0!|^$4O2O3S82Q!#rgq!#4M4IQ1nfG!#4M&!s/$S8!$m:,8!$m:/G!#4M'HfGO2S8!$l<&8!$kz&86Q2@Q86Q2AQ86!#4M48!$m7,84!#4M-!t&$HQ!sy,!%T,&8!$B_'JQ88O1Q!t;,9!#4M'!s1$85O2Q8!$m7$8:O2S8;f6f5!#4M-89Q8:!#4M18;!#4M48;!#4MN8;O1S8<!#4MJ8<!#4M'8<!#4MB8=O1!uX$=!uX%4Q2oQ8=!#3l587!#3l'85!#3l,N!#3l0G!#3l2G!#3l38>O!%fg6Q1UfF!~d=F!~d%EO3S8?O5S8@!#xS'S8A!~i&Df3O2S8B!~l2F!~l6EO3!~i&S8C!~l8FO1O3S8D!~o48?O3S8E!~o92mQ15f6O!%Gg+!}B;6f5O4O2S8F!#~I18G!#3%0H!#3%B!}1&7cf2f!u&$IQ2CQ7eO1S8!#QQ$!s1$KQ7\O4S8L!#x5l4LQ7tf5f4O3Q7wQ!#:|%S8MQ7z!xR:E!xR=E!xR%DO3S8NO5S8O!#wW?8M!#wW6CQ8M!#8^3!yM$P!xs4!t8$!$%n1Q8MO1S8R!#F,+O!#8~:E!y8%S!y85NO3S8!#r728R!y4&5O2S8U!y7D5f4!uv%!y41V!y4/!y1;Q2oQ7e!#>l6_!#>l+\!}~-J!}~1C!}~3C!}~5WO2S8X!#xodLQ7G!%kC$Q7JQ!#Y8%S8Y!#?:&!u:5C!u:,A!u:-L!u:1E!u:3E!u:5ZO2S8[O4S8\!zl8D!zl=D!zl%CO3S8]O5S8^!zl78\!z_3BQ8Y!z_4!zH$!#s}3!t'%`!z_3YO1S8a!z_FD!z_%b!z_5]O3S8c!z_3a!z_&4O2S8d!z_D4f3!z_+S8!#s}$0Q1eQ7zO!#yqJQ1UfBO1!#yvW!yS&Tf3f2!#<v$7V!#:n$!s-$7OO4S8fQ7XO4S8gQ7|!wg8g!#Eg:f0O5S8h!x'0AQ8f!x'1!sS'!wq$!wG$7!$+N28fO1S8j!ww@!#G''!#E]%S8k!sH$!#EN28!#vU$!%{D$8l!wjD3f2!#9\$m!wm&n!wm,8[!wm&S8o!wp=!{f;B!{f%AO3S8pQ!#ylC8LQ8X!#8b9BO1Q8pO5S8q!t{%rQ8r!w:+@Q8LO2S8s!w=3BO1fBO3S8t!{G1Q8p!te%u!wO3LO1S8v!wO1S8w!wR6BO!zY'O3S8x!t/4Q8pO3S8y!we3v!we&!t#$zO3S8{!whB2f1!|T-|!|T-X!|T0S8}O2S8~O2S90O2S91O2S92O2S93!#z^'8r!#z^$8sQ93Q6tf@Q8IQ8JQ8KQ7\g02RlS94f@!#>k%Q6uf@Q7^Q7bQ6vf@Q7ZQ7]Q6wf@Q!#a]'Q6xf@!#aw'f?!#zV%95O4O5O6g02TOS96Q8wQ9!tK$7iQ91Q!$Y&+!w6+2S97!tl$xQ90!#zy$!w''2S98!sA$yQ8~!#z~,Q8pO2S99!sB${Q8}!#yu18IO1S9:!s9,!#{0-8l!#{0'9;!s_/6]Q9;!tp/8zO2S9<Q9:g02TiS9=!#B,'O6Q8vQ78!vg/O4O6Q8|Q53Q1bQ8mQ1b!sq$\p-0f0g02VKg02VgS9>!#R_$?000!$kk&i2H1!#t|$Hg02WDQ1cf0O6S9?Q9>g02W`S9@Q8of0O2pB212Ci2I1X!sX$I!#zk'!#zwa!#GZ$!#GQ$!#G#-!#Fn$!#F\:!#RM-8FO4O3Q!#F+19A!#R/D!us%G!s+$=!s+$<!$o9$i2J1n!#Xh'1!#Xh$J12@!sK$;f0O1Q5K!#Qoi7:!#4:7@O!#>0;@!#5H$?O3S9BO5S9C!#KJ+9!#JF$6f>f3O2S9E!#=w1@!#KJ5?!#KJ+9FQ!#=W6@O1O3S9G!sa3Q9BO3S9H!wl:TQ15O!$JK+1c!#3c$9I!#Du+9J!w}1K!#K'C5F!#JV`5{!w68?O1Q6=O5S9L!#Id?5y!#Id6=Q5y!#<~'!$H}$!$Hl2Q5yO1S9M!#<m:!$HE$!$Gi3!sW&!vf%!vL1!#HC;5G!#G4`2vQ5?!$RG$9N!$Fq&fO2S9OO4S9PQ!$Y[$!sf39P!$EL49NO!$ELA9NO1S9Q!v5;!$E/9!sW&!v5&I!#:L+5!#CzP<!#CzY2vQ4l!vA&RQ!$p\$!vA%SO4S9T!yz8=O1Q6SO5S9U!v^8!s\<f0O5S9V!vz0;Q9R!#D14=O!$Dl$9W!vU$!$D[29RO1S9X!#D1C=O!$DC,9Y!sr$!#PV2!sm&!wI59O!wIDQ6`!#C1;5H!u}8!wp$`O5S9ZO4O2S9[Q9[!v++:Q5FO2S9\!v/3<O1f<O3S9]Q!#4k/Q6`f;O3S9^!}]3FO1S9_!#B{19`!vD6<O!yZ'O3S9a!t/4Q6`O3S9b!vW3_!vW,S9c!vZ1S!vZ0S9dO2S9eO2S9!yt$gO2S9hO2S9i!#BK'9[!#BK$9\Q9ig02X?S9jf:Q3jQ6uf:!%_=$Q6vf:Q3fQ3gQ6wf:Q!%`h'Q6xf:!%a&'f9!#B6&kO4O3Q96Q9`Q9h!#B/&gQ!#Ar$9aQ9f!#Ar+!%\j$9l!sA$bQ9e!#Ar-6`O2S9m!sB$cQ9d!$<i2jO1S9n!#Ar8!vH+!yO$?S9o!sd3hO1S9pQ!s?5fO1S9q!s?6eO1S9r!s?4f?O1Q9of3Q9rQ73!%d5,O6Q9qQ74!vS,!s:%pQ75!vr%O2O6S9sQ9nQ77!%cO&O6Q9_g02Y]S9t!$|:&O6Q9I!v<$0Q1f!{w&IS9u!#B1j!#>A$!#>8$!#=f-!#=U$!#=C;!$IU-c!xi%!#=21v!#B1K!#EC&1!$2x&1f0O1pB212G!s+$?!uMU1!$:6=Q6U!$:7K5u!#wu+5w!#TV$!s-$5pO!%@QT9w!$@V76C!$?J09T!$?%79UO!#sJ/;!#sJ,!$UV$6N!#s03!$TR$!#753!x6&6VO3Q6W!#rE89x!x1F!wa[!$~Z+!$xb59wQ!#;;%!$D4E67!v\2P!$B_I!uVH!s/$E!za2<!za-E!zaa!%Bq~!%Bq7Q4}O!%G#5S9yO!%Bofe!%@]%f0O6!#On$Q4zg02[;!%do-9zO6Q4yg02\\Q!%d|-9{O6Q4ug02^=Q43Q46O2S9|O6Q4\g02__Q47Q4;O2O6Q4tQ73!s|0}O6Q4sQ74!sz1~O6Q4aQ75!sx+:0O6Q4=Q77!sv'S:1O6!%|Z+4<!#ux+4:!sH$!#ux/4<O!%N14<!#uxN4<O1S:2!#uxJ:2!#ux':2!#uxB:3O1S:4Q2LQ!s1%5Q45!$]+45f4O5S:6O7g02aAS:7f5f4Q4<Q:4Q!sZ$O6O6!{@[!&$_3!v{+3>!v{&3?!vs03>!vs5!s:$!vsL3>O1S:8!vsL8!vs,8!vsD9!#8M$!s-$38O6!uR,!#4P%!%}D96I!$PQ<3]!$,`'3_!$,`%!#4m6!|m$7Q3H!%ra&!&1YFeQ1k!#;M/!#:x%<O2S::!%=@;!#n|64!#n|+4!#n|->!#n|07!#n|27!#n|3:!|{$<!v1=4<!v1+:3!v1>Q:6O1!uU$!z^Xf!#5'M!s-$>S:=!$,Ur3>!u]$9!w863:!w8+38!s1$S:!s6%fA!&>M$:?!w>+:!w>3:!w>5@O2O4Q3H!#[E'!yZFQ4<!#|fjU!yr$W!yr7Q!yr,!$JN$S:A!u`%@!u`&B!u`+9!u`39!u`5CO2S:DO4Q2y!#Z<?4U!#Z<66Q4UO!#B6&!&Lp$!&L_2!%k1$:E!$Ys%!#Rw,;!sU$~Q1;Q!&KS3:EQ32O3Q!&Jj&O!#RC/!wI3!{f'!vM58!vM,!$-S-=!}A16!vG36!vG5FO2S:!#[Eb!$5R,:Q1n!%X-$Q1o!s/%S:H!$5R+:HO!$5R,8O!$5R&9f8O2S:I!$4W%:J!$4=%:KQ2@Q:KQ2AQ:KO!$5R3:I!$5R+:I!t&,G!t&%HQ!sy,L!sy'!%s]'JQ:MO1Q!t;,NO!$5R&!s1$:JO2Q:JO4O3S:OO2S:P!$M{+:NQ!s:%Q!#:`/:P!#:`4!s:$!#:`K:PO1S:R!#:`KR!#:`+R!#:`A!yb6:L!yb+:J!}1&S!ye%?!ye18!ye38!ye5TO2S:UO4S:VQ1G!}17:V!||35Q:P!||+!&tm%O!||2!v2%WQ!%K:$!%NV::O!$N+-:X!sH$!&t5$!&sM2:WQ!&rD$!$ss,:DO!$y0K5!#~8XGQ:<O4S:YQ!%|Y+!v<0Y!#C&46f0O5S:Z!vS04Q4GO!$&l06f6O3S:[!s8'!tc%f0f5O3S:\!#4n2GO1S:]Q!%O]$!vp;9!vp1!$y-,6Q1Uf6!s=%!$y-K6!#nH$5O3O3S:`!wZ3]!$y'@6O4S:aO4S:b!#m:':a!#m:$:c!x6-U!x6Df4!#~8D4<Q:GO4Q:6O4O2S:dQ:d!wF+3!#Az%e!wI0!uQ$S:f!v-24f4O3S:g!uc/4=Q!%lO$O3S:hO2S:iO2S:j!wJ58!wJ1k!t=-Q!%{s$O3S:l!tB3!wJ;5!wJ%4!wJ%m!t>24=!wJ04KO4S:n!w5+4K!w5&o!w5-<!w58S:pO2S:q!#bU':d!#bU$:eQ:qQ6uf3!#N8$Q6vf3!#NV$Q6wf3!#Nx+Q6xf!#OE+f2!#bH%:rO4Q6zQ:jQ:p!sx$fQ:i!$y%%5O2S:s!s<$gQ:h!$y%-!x4$t!#`R-!%{V-!#a{/!{{&!yC$?S:u!s[0sQ!s72t!s72!w{&:u!$#3/!x\%2Q4tQ!#Q]&!#QN&:0O6S:vQ4=Q:1!$whn1!#In03>O2!#Ik:3_!#EY6Y!#EY+W!#?P&2\!#8b';!#8b2;!#8b4w!&@=%:x!#Lo9>!#Id+9!#Id'S:y!#Ig5!&ZW+!#LlH!#Q84l!s7/::O3S:z!sG,!#O,@:U!#Kz=!$Ug+4I!#O,CS:{Q:6O6g00iNS:|!tq/:zQ!sD$Q::Q:6Q5MQ4!%m~8!sF$O!&h\$8O6n0!#ZM$!&Oo$pB212<!yN[!&c^<!#@c%R!&3`/1!&XY&:AO1S:}Q2UQ4V!&XI04V!&XI':BO1S:~!#3-$!#Yh,UQ4XQ!&2v$!&RP84UO!&RPG:xQ!yU7!wB%Q2y!&G+,!&o\'!#I^8!%g4&!#IZ2!&ls&S;0!zFH!vW-!&]V$!vW/!&[z+NO1S;1!vW1;1!vW%!&[k~!&[k-3X!#Z:&[!#Z:0XO!#Z:4X!#FXN3XO1S;!#^/K;!#^/+;!#^/C;3O1Q2LQ!s-$!&Y%<X!yW4!&jAO^Q3d!v31!%^\53!%^\O3hO1S;4!v3L4!v3,4!v3D5Q3mO2S;6O4O3S;7!#7$9s!$sG-3v!uX1s!uX6s!uXPsO1S;!#_yK;!#_y+;!#_yC;!#9$,;:!#^t<!&RW'!&OGL!&O/-4aQ!%n5?4B!|B&4E!v[04B!v[5!&KV$!#gKKBO1S;;!v[L;!v[,;!v[D<!|B&<O!&IP'!&I9K!&H|IQ4LQ4P!$o8/4S!vB1!#S854!#S8O4PO1S;=!vBL=!vB,=!vBD>O1S;?!vE$!s1$@!&F5%!&E~~!&E~$!#qi/uO!&El~!&El%Q!&Eg94^Q;7Q!|n7!#vS,S;AO!#e$S!#H#1!#<g'!%x}j!&E4BsQ2CQ;9O1S;B!xR$!s1$C!&E4$;DO2!%Ie&;EQ!&Duo4!%q304j!{z1!#9M54!#9MO4hO1S;F!{zLF!{z,F!{zDGO1S;H!vN$!s1$I!&BnX;J!#zhc[Q3XO!&BnN!zcV?S;K!#OV1!s71!#OV%!s;&0Q4y!wN$!#~Mq!z@:;JQ!&A@;!ucV@S;L!u='zQ!s2,!&@K$;LQ51Q52Q!&;Z~!&;Z@h!}h$5!#:X%5!&;Z&;MO2Q!&;CK!&;-M5:!}_05=!}_05:!}_5!&:P$!}_K5:O1S;N!}_LN!}_,N!}_DOO1S;P!vH$!s1$Q!&8DX!&7`a;G!&7`$;R!#{M=h!$F\$;S!sX$5!$F\$;TO4S;U!$1EI!&4\[Q5NQ!&42'!&3t~!&3t15T!yl'W!yl1!%C955!%C9O5TO1S;!&`XK;!&`X+;!&`XC;W!}3&!&3^%4S;XO2!%sf%S;Y!}6G!&0^L5c!}61f!vH1!%?}55!%?}O5cO1S;!&4TK;!&4T+;!&4TC;!&4T%!s-$!&,tW!&,5d5q!vO1!#O555!#O5O5sO1S;\!vOL\!vO,\!vOD]Q!&%GAT!#3,%^Q2oQ;W!#3,%_O4S;`!%Y,J!%~cE!%~^-64!$'{r;X!u4&66O2S;aO4S;b!%}7/!%ynE;D!%ynm:Q;PQ!#8m%S;c!tm$OQ6BO2S;dO4Q!%xSA;c!%xS8;cO!$Z,A;!}5$eQ!%xI-!%x1?;e!%x1R;9Q6HO2S;f!$}KdhQ;HQ!#Fn%S;gQ;RO4S;hQ!%v}8;h!%v}4;gO!$HA3!v12gO1S;iQ!%vV-!%v>$!$HY9;i!$HU+!#qL&;dO!%tu~1:Q;MQ;6O4S;j!%tu9;jQ!%t^3;!%,{+!%tR$!%tA3;MO1S;kQ!%t7-!%sw$!%sf$!%s23;kQ6cO3Q!%rV-;R!utDf:!#xQD;DQ;f!%rQ+;lQ;l!uC+9Q;DO2S;m!uF'h!s+$!%r42;DO1S;nQ6kO3S;oO2S;pO2S;q!sT$o!s+$p!s+$!%qG2;n!%qG4;6!uO8S;rO2S;!%qG+;l!#vk$;mQ;sQ!%qB$sQ;BQ;CQ3AQ6yO6Q6zQ;qQ;!%pD&;pQ!%p:';oQ!%p'0!%oB$76Q;nQ78!sr/!%mIy!#5f%!#5dJ!$PVf;Y!#FNJ[Q!%lEA!#e#+;]!#c#%S;t!%lEt!s+$!%l?$!%k{'7<Q!%kd'!%kW~!%kWA7B!#C>/7!#dG07!#dG57!#dGO7BO1S;!%Q5K;!%Q5+;!%Q5C;vO1S;wQ2LQ!s1%x!%hm{7P!v61R!v66R!v6PRO1S;!'>|K;!'>|+;!'>|C;zQ7WO2S;{!%RKP^!#mv-7a!uh1^!uh6^!uhP^O1S;|!uhL|!uh,|!uhD}Q!%TKG!%aP+!%^nF!%^i@!%^T~!%^T17o!}[1r!wa1o!wa6o!waPoO1S;~!waL~!wa,~!waC<0O1S<1Q2LQ!s1%2!%[j^<0Q7yO2S<3!{AQB!#88+v!yAJ!%Z#'!%Wl^!%W/z86!%TM/89!y$086!y$5!%VQ$!y$K86O1S<!#{5K<!#{5+<!#{5C<!#aL%!s-$!%TE&<5Q!%SA%!%RZ-<6Q!%P/L^!%P/%<7Q2CQ;}O1S<8Q2L!s1&9!%P/$<:!%P/po!%P/%<1Q!{A&S<;Q<3O4Q!%OHA<;!%OH8<;O!#HK&!%O<$!%O'3<;O1S<<!$}F:!%Nr$!%N`3<<Q8UO3Q!%MzL;}Q8WO2S<=!%LvgB!%Lv%;wQ!#=A%S<>!}J&8ZO2S<?O4S<@Q!%K38<@!%K34<>!vJ,_!s+$!%Jn2<>O1S<A!vJ<b!s+$!%JK2<AQ8dO3Q!%In-<3O!%In~!%In1R!%In+;z!#]6%z!%In&<BQ;{O4S<C!%In9<CQ!%IR3<B!vJ,!%IA8<BO1S<D!vJ<!%I'8<DQ8lO3Q!%HK-<?!vJ&S<E!vM=Q!%H%F<:Q<=O4Q!%Gd%<FQ<!%^1&6f@Q<:O2S<G!uO't!s+$!%GA2<:O1S<H!%'D1<I!uR-x!s+$!%Fp2<HQ8zO3S<JQ!%F;-;{!xy0S<KO2S<LO2S<MO2S<NO2S<OO2S<P!#OR'<F!#OR$<GQ<P!%F;$<7Q<8Q<9Q7\Q!%F6$^f2f1Q95O5O6Q96Q<IQ<O!%&C%<NQ!%E7'<MQ!%E$'<LQ!%Dp$<JQ<!#uH1Q<7O1S<QQ!%DP69<Q<QQ9=!#69'O6Q<HQ78!tg/!%D;&9?Q9>Q9@Q<E!%CA+!x5$!%C<k<6Q!%B?_!%B:~!%B:-;tQ!%AS-<RQ!%?GE;S!#9n`;`Q!%?&A;^!%?&8;^O!%?&A;^O1S<S!~V;!%?&9!sW&!%?&O;T!%?&d:!#h&$<T!#d,%1fO2S<UO4S<V!%?&9<!$\}3<Q<TO!#c{A<TO1S<W!v5;!#d$9!sW&!%:_4;_O!%?&~!%?&-!#wL%<!#i7$G!vA&YO4S<ZQ!%>e8<ZQ!%>I3<X!vA+!%>89<XO1S<[!vA;!%=z9!sW&!vA5<!$ZrD!%=z>;UQ!%=]%<\Q<\!#cW-SO2S<]!uC']!s+$!%=:2;SO1S<^!#8t2_!uF-a!s+$!%<i2!sZ&!$ZB$<`!uI1Y!uI0S<aO2S<bO2S<cO2S<dO2S<eO2S<f!#8y+\!#8y%]Q<fQ!%<d$hQ9k!%<#$<_Q<e!#8b&d!%<#+<cQ!%;p'<bQ!%;`$<`Q<a!#8I-!%:r$9sQ<^Q9t!#}g&O6Q!%8yl<RQ!%7|~!%7|~!%7|2s!#T#+;]!#Bd%]!%7|Z<g!#c17;d!#c%0<Z!%7|A!%6n~!%6n@<g!%6nM;a!uN2V!%6n~!%6n~!%6n/!$7G<!%5p;!$7GP!%5p7Q!%5`%Q!%5O%Q!%5B$!$bC8!$Yc,7!$?`&:!#Ux/47O!$?`47!#UxN47O1S<h!#UxKh!#Ux+h!#UxCiO1S<jQ2LQ!s1%kQ45Q:6O7Q!%4%&7Q<jQ!s>$!%4%y9!$Xm&<!vW039!vW5!+Ei$!$S-K9O1S<l!vWLl!vW,l!vWDm!#YQ%m!%4%Q;f!$7Z=X!#^{+!%0v>!z~$!%4%j7O2S<n!#r9;<Q:;O2S<o!$f%=7!u,+<iQ!%2}B!%1iu9!tI$mQ!%0_Y7!#]>jP!vP$>Q:CO2S<p!%/UEP!%/U9!$}W+!%/U:PO1S<qQ!%/UO<q!%/UR<iQ:FO2S<r!#Jl`:K!#oS%:N!~C0:K!~C5!%,m$!~CK:KO1S<s!~CLs!~C,s!~CBQ:TO2S<tO4S<u!%&]9<u!%&]5KO!%&]B!u'$vQ!%&]2!%&A?<v!%&A4<pO!%&A~1:Q4BQ<oO4S<w!%&A9<wQ!%&&4!#^?+!%%v$!%%e4BO1S<x!%%e3!%%I$!%%8$!%$_3<xQ:bO3Q!%$'-<tO!%$'g7Q<r!%$'+<yQ<y!uG+3!#5|%!$oA&!%#w$!%#f1a!%#f+<{O2S<|O2S<}!sP$k!s+$l!s+$!$~`3aQ:nO3Q!$~A-<o!uK8S<~O2S=0!#L,+y!#L,%zQ=0Q:rQ6zQ<}Q<~Q!$}\$<|Q!$}R'<{Q:tQ:v!#K>f1<!#9@539O!${S;;3Q!$zV'=1!#;D99!#9=+m!#9='S=2!#9@5!$zVq<nO3S=3!#=ZJ<t!#;S=!#uW,<!#=ZCS=!z1$6Q!$zQ0=3Q!s?$Q<n!$zQ@!sF$O!$zQ~!$zQ?!$g|,!$vx$!$zI$;=!$vp1=!$vp$!$zA5PQ;?Q!$g&$!$zA9P!$shH=1Q!y@7!w,%!$zA,!$yVG!vfo1!+fJ2!$}q%!+hN'!#;6$!+gs0:S!%C9$!yo%iQ:PQ:QO!+d,,:KQ:N!+d,Y:>O!+cX2:!'mz$=5!we0!+cQ+8!+cQc6H!$8/&!+ajSGO!%e;,L!#<H?!%#E&!#<D3hO!#@z?!#32-!xV{1|!+qE$Q:HQ:If8O3S=6O1S=!'r7,=!'r7-Q24Q!sH%!%Hf%26!s6&9!%Gj%=!+k'&=;O!+nO6=!%Qh$!yb12?Q=;Q2@!s+$AQ!sa%!%I<0=!+EF'FQ=9!ta,GQ!tY%HQ!tQ'!tN'!'rl,=<O1Q!th,!'rl+!s1$=:O2Q=:!#8%$>O2Q2NQ==Q=!$#y$!ts+=;Q==!+lMdQ24Q1jQ36Q37f:O3S=?!+{`+Q!s3%!vh%@!#EI'XO2Q!{o;=@!+lB}!t{'qQ3@f<O3S=AO1S=!'bI%26Q!s6%!+n1$!#6w$!ub0!sP%5Q!sH0!'GW/!sI$S=D!%8r,=D!#Fw3!}\~!}\0!+z<%:f9!{s%EO1O1S=!'K:8=!'K:,!~,+S=G!~0Fg02bgQ1jf6!$+p$O1g02d@!s5+!#W{[1C!y5&?Q=EQ1GO5!ux%!tdHi2K1J!s4$K!s+$4!s+$5!s+$6i2L1!,>x$L!s+$:!s+$8f2!#dT$i2M3w_si2N3w_ci2O3w_rn0112601013112M12N12Oi2P1!'3m$Pi2Q5flush!s5$Qo").
Qed.

  (* ------------------------------------------------------------------- *)
  (** *** one inflate() call (head-less): keeps [JST]; allocates at most the window *)
  (* ------------------------------------------------------------------- *)
  Definition WPOST (s : inflate_state) (i : nat) (L : list zev) (s' : inflate_state) (zr : ZRet) (i' : nat) (L' : list zev) : Prop :=
    (i' = i /\ L' = L /\ is_window_blk s' = is_window_blk s)
    \/ (is_window_blk s = None /\ i' = S i /\ L' = EV i RWI :: L
        /\ is_window_blk s' = option_map fst (GR i)
        /\ (GR i = None -> zr_rc zr = Z_MEM_ERROR)).

  Lemma inflate_h0_post : forall s zc flush i L b0, JST b0 s ->
    exists s' zr i' L', inflate_h0 ivar_16 HK s zc flush (GH i L) = Prog.MRet ((s', zr), GH i' L') /\ JST b0 s' /\ WPOST s i L s' zr i' L'.
  Proof.
    intros s zc flush i L b0 J. unfold inflate_h0.
    rewrite (inflate_hm_headless' ivar_16 HK flush s zc gz_header_zero) by (destruct J as (_ & _ & C & _); exact C).
    unfold inflate_mh. rewrite (proj1 (gmode_check s)) by (destruct J as (_ & _ & _ & D); exact D). cbv zeta.
    set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s).
    assert (J1 : JST b0 s1) by (subst s1; destruct (is_mode s =? TYPE); [apply JST_TYPEDO; exact J| exact J]).
    assert (W1 : is_window_blk s1 = is_window_blk s) by (subst s1; destruct (is_mode s =? TYPE); [apply wb_mode| reflexivity]).
    clearbody s1.
    match goal with |- context [inf_loop ivar_16 flush ?w] =>
      pose proof (inf_loop_keepsB ivar_16 flush w (JST_wbnz b0 s1 J1)) as [KB KW];
      pose proof (inf_loop_mode ivar_16 flush w (proj2 (proj2 (proj2 J1)))) as KM;
      destruct (inf_loop ivar_16 flush w) as [stop w1] end.
    cbn [fst snd w_s] in KB, KW, KM.
    assert (J2 : JST b0 (w_s w1)) by (eapply JST_ibk; [exact KB| exact KM| exact J1]).
    assert (W2 : is_window_blk (w_s w1) = is_window_blk s) by (rewrite <- W1; exact (ibk_wblk _ _ KB)).
    destruct stop as [|rc].
    - (* leave path *)
      destruct (inf_leave_h_post flush w1 i L b0 J2) as (s' & zr & i' & L' & E & J' & W').
      unfold sbind. rewrite E. cbn [Prog.mbind fst snd]. unfold sret.
      eexists s', zr, i', L'. split; [reflexivity|]. split; [exact J'|].
      unfold WPOST. rewrite <- W2. exact W'.
    - (* return from inside the loop *)
      unfold sbind, sret. cbn [Prog.mbind fst snd].
      eexists _, _, i, L. split; [reflexivity|]. split; [exact J2|]. left. auto.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** uncompress2's do-while body and loop *)
  (* ------------------------------------------------------------------- *)
  Definition WPOSTx (s : inflate_state) (i : nat) (L : list zev) (x' : u2st) (i' : nat) (L' : list zev) : Prop :=
    (i' = i /\ L' = L /\ is_window_blk (u2_s x') = is_window_blk s)
    \/ (is_window_blk s = None /\ i' = S i /\ L' = EV i RWI :: L
        /\ is_window_blk (u2_s x') = option_map fst (GR i)
        /\ (GR i = None -> u2_err x' = Z_MEM_ERROR)).

  Lemma hbody_post : forall source x i L b0, JST b0 (u2_s x) ->
    exists x' i' L', uncompress2_hbody ivar_16 HK source x (GH i L) = Prog.MRet (x', GH i' L') /\ JST b0 (u2_s x') /\ WPOSTx (u2_s x) i L x' i' L'.
  Proof.
    intros source x i L b0 J. unfold uncompress2_hbody.
    destruct (u2_avail_out x =? 0); destruct (u2_avail_in x =? 0);
    match goal with |- context [inflate_h0 ivar_16 HK (u2_s x) ?zc Z_NO_FLUSH] =>
      destruct (inflate_h0_post (u2_s x) zc Z_NO_FLUSH i L b0 J) as (s' & zr & i' & L' & E & J' & W');
      rewrite (sbind_run _ _ (GH i L) _ _ E); unfold sret;
      eexists _, i', L'; split; [reflexivity|]; cbn [u2_s u2_err]; split; [exact J'|];
      destruct W' as [W'|(W1 & W2 & W3 & W4 & W5)]; [left; exact W'| right; repeat (split; [assumption|]); intros X; cbn [zr_rc] in W5; exact (W5 X)]
    end.
  Qed.

  (** loop states: before any window attempt (A) or with the window granted at tick [iw] (B); after a denied attempt (C) the loop exits *)
  Definition stA (x : u2st) (i : nat) (L : list zev) (i0 : nat) (L0 : list zev) : Prop := is_window_blk (u2_s x) = None /\ i = i0 /\ L = L0.
  Definition stB (x : u2st) (i : nat) (L : list zev) (i0 : nat) (L0 : list zev) : Prop :=
    is_window_blk (u2_s x) = Some (Z.to_N (TK i0)) /\ DEN i0 = false /\ i = S i0 /\ L = EV i0 RWI :: L0.
  Definition stC (x : u2st) (i : nat) (L : list zev) (i0 : nat) (L0 : list zev) : Prop :=
    is_window_blk (u2_s x) = None /\ DEN i0 = true /\ i = S i0 /\ L = EV i0 RWI :: L0.

  Lemma GR_some : forall i b g, GR i = Some (b, g) -> DEN i = false /\ b = Z.to_N (TK i).
  Proof. intros i b g. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZLogCompress.gr. destruct (DEN i); [discriminate| intros E; injection E; auto]. Qed.
  Lemma GR_none : forall i, GR i = None -> DEN i = true.
  Proof. intros i. unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec.ZLogCompress.gr. destruct (DEN i); [reflexivity| discriminate]. Qed.

  Lemma hloop_post : forall k source n x i L b0 i0 L0, Z.to_nat n = k -> JST b0 (u2_s x) -> (stA x i L i0 L0 \/ stB x i L i0 L0) ->
    exists x' i' L', uncompress2_hloop ivar_16 HK source n x (GH i L) = Prog.MRet (x', GH i' L') /\ JST b0 (u2_s x')
                    /\ (stA x' i' L' i0 L0 \/ stB x' i' L' i0 L0 \/ stC x' i' L' i0 L0).
  Proof.
    induction k as [|k IH]; intros source n x i L b0 i0 L0 Hn J ST.
    - exists x, i, L. unfold uncompress2_hloop. rewrite sloopZ_le0 by lia. split; [reflexivity|]. split; [exact J| tauto].
    - unfold uncompress2_hloop. rewrite sloopZ_step by lia. fold (uncompress2_hloop ivar_16 HK source (n - 1)).
      destruct (hbody_post source x i L b0 J) as (x1 & i1 & L1 & E1 & J1 & W1).
      rewrite (sbind_run _ _ (GH i L) (u2_err x1 =? Z_OK, x1) (GH i1 L1)) by (rewrite (sbind_run _ _ (GH i L) _ _ E1); reflexivity).
      cbn [fst snd].
      (* where we stand after the body *)
      assert (ST1 : stA x1 i1 L1 i0 L0 \/ stB x1 i1 L1 i0 L0 \/ (stC x1 i1 L1 i0 L0 /\ u2_err x1 = Z_MEM_ERROR)).
      { destruct ST as [(SA & -> & ->)|(SB & DB & -> & ->)]; destruct W1 as [(-> & -> & W)|(W0 & -> & -> & W & WR)].
        - left. unfold stA. rewrite W, SA. auto.
        - destruct (GR i0) as [[b g]|] eqn:G.
          + destruct (GR_some _ _ _ G) as [D ->]. right; left. unfold stB. cbn [option_map fst] in W. auto.
          + right; right. unfold stC. cbn [option_map] in W. pose proof (GR_none _ G). auto.
        - right; left. unfold stB. rewrite W, SB. auto.
        - rewrite SB in W0. discriminate W0. }
      destruct (u2_err x1 =? Z_OK) eqn:EZ.
      + (* another trip: not the denied case *)
        destruct ST1 as [S1|[S1|[S1 ER]]]; [| | rewrite ER in EZ; discriminate EZ].
        * apply (IH source (n - 1) x1 i1 L1 b0 i0 L0); [lia| exact J1| left; exact S1].
        * apply (IH source (n - 1) x1 i1 L1 b0 i0 L0); [lia| exact J1| right; exact S1].
      + unfold sret. exists x1, i1, L1. split; [reflexivity|]. split; [exact J1|]. destruct ST1 as [S1|[S1|[S1 _]]]; tauto.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** THE RUN of uncompress2 from the empty log: <= 2 calls, allocations then their frees *)
  (* ------------------------------------------------------------------- *)
  Theorem uncompress2_run : forall dl inb n,
    exists a g', uncompress2_hm ivar_16 HK dl inb n (GH 0 []) = Prog.MRet (a, g')
      /\ zg_sched32 g' = sc /\ zg_cfg g' = cf
      /\ (exists k, zg_tick g' = ticks k t /\ (k <= 2)%nat)
      /\ (exists es, allocs_only es /\ Forall req_okT es /\ (nZA es <= 2)%nat /\ rev (zg_log g') = es ++ frees_of es).
  Proof.
    intros dl inb n. unfold uncompress2_hm. rewrite (sbind_run _ _ (GH 0 []) _ _ (inflateInit2_gh 0 [] _)).
    destruct (GR 0) as [[b g]|] eqn:G0'.
    2: { (* the state block denied: no stream *)
      unfold sret. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg zg_tick zg_log gh]. split; [reflexivity|]. split; [reflexivity|].
      split; [exists 1%nat; split; [reflexivity| lia]|].
      exists [EV 0 RSI]. pose proof (GR_none 0 G0') as D0. unfold ev. rewrite D0. cbn.
      split; [repeat constructor| split; [repeat constructor| split; [cbn; lia| reflexivity]]]. }
    destruct (GR_some _ _ _ G0') as [D0 ->].
    destruct (iinit_state ivar_16 g (Z.to_N (TK 0)) (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [s0 z0] eqn:EI.
    pose proof (iinit_JST g (Z.to_N (TK 0)) (zs_set_msg MSG_NULL (zc_strm (mkZCall [] 0 zstrm0)))) as [J0 W0]. rewrite EI in J0, W0. cbn [fst] in J0, W0.
    cbv beta iota.
    match goal with |- context [uncompress2_hloop ivar_16 HK inb ?fuel ?x0 ] =>
      destruct (hloop_post (Z.to_nat fuel) inb fuel x0 1%nat [EV 0 RSI] (Z.to_N (TK 0)) 1%nat [EV 0 RSI] eq_refl J0
                  (or_introl (conj W0 (conj eq_refl eq_refl)))) as (x' & i' & L' & EL & J' & ST') end.
    rewrite (sbind_run _ _ (GH 1 [EV 0 RSI]) _ _ EL). cbv beta iota zeta.
    match goal with |- context [inflateEnd_m HK (u2_s x') ?zc] =>
      destruct (inflateEnd_log req_zc G0 (u2_s x') zc (GH i' L')) as [r ER] end.
    assert (CK : inflateStateCheck (u2_s x') = false) by (apply (proj1 (gmode_check _)); destruct J' as (_ & _ & _ & D); exact D).
    rewrite CK in ER.
    (* zlib 1.4 (model move M3,                  ): the 1.4 body has no (destLen_out, lft) case split before
       inflateEnd (the 1.3.1 text destructed its two tests here) *)
    rewrite (sbind_run _ _ (GH i' L') _ _ ER); unfold sret;
      (eexists _, _; split; [reflexivity|]); cbn [zg_sched32 zg_cfg zg_tick zg_log gh]; (split; [reflexivity|]); (split; [reflexivity|]);
      unfold iend_frees; (destruct J' as (SB & _ & _ & _)); rewrite SB;
      (destruct ST' as [(WA & -> & ->)|[(WB & DB & -> & ->)|(WC & DC & -> & ->)]]);
      first [rewrite WA| rewrite WB| rewrite WC]; cbn [ofree app rev];
      (split; [first [exists 1%nat; split; [reflexivity| lia]| exists 2%nat; split; [reflexivity| lia]]|]);
      unfold ev; rewrite ?D0, ?DB, ?DC; cbn [rev app];
      first [ exists [ZA (Z.to_N (TK 0)) RSI]; cbn; split; [repeat constructor| split; [repeat constructor; apply req_RSI| split; [lia| reflexivity]]]
            | exists [ZA (Z.to_N (TK 0)) RSI; ZA (Z.to_N (TK 1)) RWI]; cbn; split; [repeat constructor| split; [repeat constructor; first [apply req_RSI| apply req_RWI]| split; [lia| reflexivity]]]
            | exists [ZA (Z.to_N (TK 0)) RSI; ZD (TK 1)]; cbn; split; [repeat constructor| split; [repeat constructor; apply req_RSI| split; [lia| reflexivity]]] ].
  Qed.
End Ghost.

(* ===================================================================== *)
(** ** THE PREMISE of the top assembly: [ZArmsFacts12.LOGU2_stmt] *)
(* ===================================================================== *)
Theorem LOGU2 : LOGU2_stmt.
Proof.
  split.
  - intros dl inb n t sc cf a g' E.
    destruct (uncompress2_run t sc cf dl inb n) as (a0 & g0 & E0 & _ & _ & _ & es & HA & HR & Hn & HL).
    change (gh t sc cf 0 []) with (mkG t sc cf []) in E0. rewrite E0 in E. injection E; intros <- <-.
    split.   (* J3 (e): the requests, and the per-call count (log_reqsN 2) *)
    + rewrite <- (rev_involutive (zg_log g0)), HL, rev_app_distr. apply Forall_app. split; apply Forall_rev; [apply frees_onlyZ_reqT, frees_of_onlyZ| exact HR].
    + rewrite <- nZA_rev, HL, nZA_app, (frees_onlyZ_nZA _ (frees_of_onlyZ es)). lia.
  - intros dl inb n _ _ [t sc cf lg] Hlg. cbn [zg_log] in Hlg. subst lg.
    destruct (uncompress2_run t sc cf dl inb n) as (a0 & g0 & E0 & Hsc & Hcf & (k & Htk & Hk) & es & HA & HR & Hn & HL).
    exists a0, g0. split; [exact E0|]. split; [| exact I].
    constructor; cbn [zg_sched32 zg_cfg zg_tick zg_log].
    + exact Hsc.
    + exact Hcf.
    + exists k. split; [exact Htk| lia].
    + rewrite <- (rev_involutive (zg_log g0)), HL, rev_app_distr. apply Forall_app. split; apply Forall_rev; [apply frees_onlyZ_reqT, frees_of_onlyZ| exact HR].
    + rewrite <- nZA_rev, HL, nZA_app, (frees_onlyZ_nZA _ (frees_of_onlyZ es)). lia.
    + apply (balanced_lifo (zg_log g0) es HA HL).
Qed.


(* ===================================================================== *)
(** ** the              obligation of uncompress2 (pf m0090,           ): the scalars the arm prints / the byte count it copies.
    NOT provable by the shallow passes of this file: every conjunct needs the put+left / next+have / total_out / ret bookkeeping
    through the 31 inflate arms plus fuel sufficiency = mz's deep lane [InflateInvCall.inflate_ui] (leaf predicate [zret_ok]),
    whose leave obligation [leave_ui_stmt] is open.  Recorded here as the ONE shared text; a named pure premise [U2SHAPE] of the
    arm-2 walk until M2's inflate lane (or a relational pass here) discharges it. *)
(* ===================================================================== *)
Definition uncompress_shape (dl n : Z) (a : (Z * list Z * Z) * Z) : Prop :=
  let '((rc, out, dl'), slen') := a in
  - 2^31 <= rc < 2^31 /\ 0 <= slen' <= n /\ 0 <= dl' < 2^64 /\ zlength out <= dl /\ (rc = Z_OK -> dl' = zlength out).

Definition U2SHAPE_stmt : Prop :=
  forall t sc cf dl inb a g', 0 <= dl < 2^63 -> bytesZ inb ->
    uncompress2_hm ivar_16 HK dl inb (zlength inb) (mkG t sc cf []) = Prog.MRet (a, g') -> uncompress_shape dl (zlength inb) a.
