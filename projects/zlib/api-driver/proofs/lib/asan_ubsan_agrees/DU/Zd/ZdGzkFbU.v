(*         (Part D, FG (C),           ): the gzhead transfer of DeflInst6x's SAFE predicates, part 2: FB6 (the flush
   block's safety: fb_safe with its send / compress / build_tree conditions, tfb_keeps, cty, FBS) reads no gzhead.
   `P (set_gzhead s g) <-> P s` for each predicate, by ZdGzkTac's congruence walk over             's gzsw base; the
   Fixpoint predicates by induction on their fuel. NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel
  RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11 DeflateInvKeep OverlayFBS RefDeflFastOk FB6
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdGzkTac ZdGzkBtU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkFbU () := KReplay.lz_vm "##d;I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4k6ZIface3arr!sz\2DU2Zd8ZdGzkTac7gzk_andC56Stdlib6ZArith6BinInt1Z2leK!vb?1!w$,4Init5Logic3and00!s{<3addC!wBx>ds_lit_bufsize!t3y:set_gzhead!v:@2!sD=8positive03C!v_8not!vx82eq!yhn=CompressModel8sym_dist!x|>!sB=3sub!ugG2!{vs7arr_get!v4z6sym_lc!uQG1!z-y=length_code_a!t2y8LITERALS!t,y6d!u4$!t'l9Send!we&bs_ok!xkz9sym_calls!}],7Classes?Relation!s6&;reflexivity!~39iff!smE=iff_R!sq&e!sV59MorphismsMtrans_co_eq_inv_impl_m!sE&!t8E>iff_Tran!z}%!~8<AProper_instance_0C4!sQ&;setoid_ring6Ncring>ring_plus_compC5!tU+!|>&6PosDef3Pos3ad!#9q<7pos_!#3[?1Z03!#4><mul!sC=opp!u;8>!u;%_initial4Zops!sOG2Zr!|HtGzSw0Cgzsw_!#:u1!y'>?eq_p!wv%proxy!#>hoimp!tJ5>!tJ+_Prop@not_iff!zG>!t|,<PER!zpN?Equivalence_PER!{JFeq_e!s[,!v+hFbU;!#;q&_gz!uV?@!~r'e!w[&!sS?:respectful!z19Algebra_syntax8equality!}D?;eq_not!v1%!tJ>I!tw,!u%0xy!s\?J!sR,eq_dom!sc,!tc?=!|H$sub!#3$$!t/>N!#5_'_partial_app!yH,!#?1q4parr!ykE<eq!#7H,!yij9!#?N$_gz!sxmbs_ok_gz!#Dy19Datatypes4list00!sF=prod!#EG]!t`2<!#<='!u]_!#C6Eok!uI<3nat00C!sE;7nat_ind!tlz5cb_okK!tL1!#MK,!#Mf84True00K!sB=1K!uf@1!xP=bool!#Nj>ltb!#DBx;ds_sym_next!#DGu7sbs_run!}Vp!|\$!#Cc78eq_ind_r!wk82eq!#J<uGzSw0@!#>_&!vjd!ug2:!v_&!#4@jTac6gzk_i!#G'Feq!#Ep,!{BA2!#Zex7tree_id!#Sum!t-03Dad!{]v<send_!u2$ok!~4<6to_nat!#5\;3f!#U\=3eqbK!#9$@1!t$=sn!#[By3Le!~Kl?!vd/!#:Jn!}q/18!}q$!xvo<RefSendTree4>!u;,safe".
Local Open Scope Z_scope.

(** ** the send / compress layer *)

Lemma sbs_run_gz : forall cs s g, sbs_run (set_gzhead s g) cs = set_gzhead (sbs_run s cs) g.
Proof. induction cs as [|[v l] cs IH]; intros s g; cbn; [reflexivity|]. rewrite gzsw_send_bits. apply IH. Qed.

Lemma BINV_gz : forall PBL s g, BINV PBL (set_gzhead s g) <-> BINV PBL s.
Proof. intros. unfold BINV. autorewrite with gzsw. reflexivity. Qed.
Lemma sb_room_gz : forall PBL s l g, sb_room PBL (set_gzhead s g) l <-> sb_room PBL s l.
Proof. intros. unfold sb_room. autorewrite with gzsw. reflexivity. Qed.
Lemma PBB_gz : forall s g, PBB (set_gzhead s g) <-> PBB s.
Proof. intros. unfold PBB. autorewrite with gzsw. reflexivity. Qed.
#[export] Hint Rewrite sbs_run_gz BINV_gz sb_room_gz PBB_gz : gzk.

Lemma sbs_ok_gz : forall PBL cs s g, sbs_ok PBL (set_gzhead s g) cs <-> sbs_ok PBL s cs.
Proof.
  intros PBL cs. induction cs as [|[v l] cs IH]; intros s g; cbn [sbs_ok]; [tauto|].
  rewrite gzsw_send_bits, IH, sb_room_gz. tauto.
Qed.
#[export] Hint Rewrite sbs_ok_gz : gzk.

Lemma sym_lc_gz : forall s g sx, sym_lc (set_gzhead s g) sx = sym_lc s sx.
Proof. intros. unfold sym_lc. autorewrite with gzsw. reflexivity. Qed.
Lemma sym_dist_gz : forall s g sx, sym_dist (set_gzhead s g) sx = sym_dist s sx.
Proof. intros. unfold sym_dist, sym_d0, sym_d1. autorewrite with gzsw. reflexivity. Qed.
Lemma sym_calls_gz : forall s g lfc ldl dfc ddl sx,
  sym_calls (set_gzhead s g) lfc ldl dfc ddl sx = sym_calls s lfc ldl dfc ddl sx.
Proof. intros. unfold sym_calls. rewrite ?sym_lc_gz, ?sym_dist_gz. reflexivity. Qed.
#[export] Hint Rewrite sym_lc_gz sym_dist_gz sym_calls_gz : gzk.

Lemma sym_ok_gz : forall PBL s g lfc ldl dfc ddl sx,
  sym_ok PBL (set_gzhead s g) lfc ldl dfc ddl sx <-> sym_ok PBL s lfc ldl dfc ddl sx.
Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkFbU ()) [] "##`,p%1p%2p%3p'2g0000S10g000NS11Q!s1$24S12Q!s%,0g003HS13g004XS14g0054S15f0O2S16Q16g005RS17Q!sC%mS18Q!s%'g006JS19g007oS1:f6f5O2S1;O1S1<!sj%=g009PS1>g009nS1?O1O2S1@Q1>Q!s3'A!s3/Bf7O2S1CQ17g00:SS1Dg00:lS1E!u#%;FS1FQ1;!t-%GQ15O3S1HO1S1Ig00<fS1Jg00=BS1KQ1FQ1:f7f6O2S1Lf1O2!t:/MQ!tf$=_S1NQ!s%N?O1!s$AS1OO2pB1!wK$PQ17Q1H!s+$4Q15g00>DS1QQ10f4g00?\S1RQ!tl%S1SO3S1TO2!sR$T!to%A:S1UQ!s%&!tK+S1VO2!t5,W!t/$I!s+$!t8&Q!t3&!wx'Q!v`%A_S1XQ1SO3g00CCS1Y!v5/O3S1Z!tN&ZQ!t2%!sx32g00DbS1[Q1MO1O3S1\!sX&\!sX&!tf,]g00F?S1^f7Q1;g00GYS1_Q1;f4f3f2f1f0O6S1`O3S1aO2S1bO2S1cO2S1d!tH,!z4,Q19f6O1!xm%e!x=/f!s3/g!s3/h!yk%i!st$DQ!ya$Q1Ff6!sl%j!y[&kO1S1lQ1JQ!yQ$f7!yG3mQ!xG/n!su$k!w56R!sa%S1oO3S1p!v:&pQ!wx1q!s`$l!wxCQ1XQ1oO3Q!wn5r!t$&r!wn;Q1[Q1m!wi%s!sS&s!wi4tQ1^f7f6Q1_f6!w]1uO3S1vO2S1wO2S1xO2S1yO2g00I:S1zp-0g00IhS1{g00JAS1|Q16O4Q13Q1CQ1iQ1dQ1yg00K1S1}p-0Q!sP$KkS1~!sH%g00L\S20Q1BQ1hg00MGS21!un$5!ud'!s4$!s%&f1f!s0,2!|/%N!t~%2S22O1g00NSS23!s9%i201yi212y'n0112000030010121!s'$!sr-23f0f1!uT$O4Q22O1!sY9i221xi232x!sz%2!sG,3!s'$pB0120!s+$2S24g00ORS25Q1Kg00OoS26!zB%!t{$PLS27g00Q5S28Q1AQ1gQ!uw424Q!sf$Q!sa,Q27Q28Q1@Q1f!sWP=Q1e!sWP<!}&&g00Q\!#84$f0f0g00SFS29Q10f0O2O!#7{'!sz,9!t3$!|O+2:!sK7!s;;f7f7!si%!}u$2;O6!yh$iQ29!y`$iO2Q!zB$Q1{Q1|Q1iO4O:!z:$PQ1nQ1cQ1xg00T2S2<Q1IQ!~;,G!td/=!~5$S2>!sD'j!sD/?!sD&@Q!{#'Q1~!st%g00UBQ1HQ1kg00V4!ud$!xG+V]!s61WO!s0$O3!tM$jg00X@f6f5f0O3S2A!wS$5!vR'5O2S2BO9S2CO3!u/$l!um'l!um3lO4O:S2D!to02>Q2@g00YTS2!#5F$0p-0pB1!zX$1!zX$Fg00ZAS2G!sF2g00ZhS2H!#8~$[US2I!}G38!yD$!}@%8f1Q26f0O1O2i241n!{`$4i251m!s1$5S2J!yn1O9O2S2KQ!tI$!u'$!sA&1{O4S2LO4S2Mg00\=S2NQ2FQ!s4$]3S2O!tz2Q2LQ!s;$!v/+O4O4O3Q1JQ2=Q2?g00]j!u58!tc3!{S$GQ1jQ2A!zP8S2PQ1OQ1O!wl'OO2O:Q2@!s%$!wd$2@!wd22@O4O:O6!zU$WQ1qQ1bQ1wQ2<!yO%!#7Z23Q1R!#@m&2QO3S2RO2S2SQ14Q2RQ1VO2S2T!#8:43Q1R!#:o%2UO3S2!sO$W!s]$V!s]&XO2!{'1!tO$2C!tU$k!yv'k!yv3k!|e'2SQ2WQ2TQ2X!z&1SQ2Wg00^TS2Y!wf3!v~+L!tZ$!wN$2BQ2RQ2VQ2Yg00_OS2Z!xm&0Q10i261i!sd$!wd$!sB&O1S2[Q!zj'!yG,!s-%O4S2\!v%%O1Q2!s\+!t\&!ss$!#;6%2]Q2G!sF7Q2[Q2\O4S2^Q2NQ2]Q2^Q2O!sQ9\Q!zI'!~A-`d!t[+_!zC%Q!s7+`f3Q29!ss'f3O2S2aQ2QQ2Ug00aS!~i,bO;S2cO;!w3$W!yo'W!yo3W!w]%!wN/!w`$20!v{'cQ1VQ1V!zl'!xr$dO6!sK$X!s~'X!s~3X!zo%!zq&]Q1tQ1aQ1vQ!#6C+7!z<6!#@@0!zy%eQ1YO2S2!#By-2gO3S2hO2S2i!y$$h!th&jO2S2!{v41Q1[Q2=O1S2lO3S2mO2S2n!s_$m!s_&oO2S2p!{y&!tfC!|&$q!tf&r!tf/sO3S2tO2S2u!t,$t!t,&vO2S2w!tf9?O1S2xO3S2yO2S2z!s_$y!s_&{O2S2|O2Q2D!|L$kQ2wQ2pQ2|!s5$iQ2uQ2jQ2v!x31!s>%!|VLhQ2tQ2Y!{7<!|?'2H!s+$!#7p2!#>68O9O2!|i/}!|i0!|O@}O4S2~!|O'~!|O<}Q!|23f3Q2aQ2gQ2s!#@-N2fQ2r!sWPeQ2q!vQ?!#3O,`!yK$!}m+Q1XO2!}k%Q2bO;Q1YQ1Y!|o'Y!#A<8:O@O;S30O;!xH$u!}0'u!}03u!~05!y5$20!xU&30!~0'!}}$v!s%$!ss%v!ss3v!#9n+2nQ2zQ2oQ2{!t+1!s>%!z%LmQ2y!vVKf1!#5D-1O2Q2lQ2xQ!#?s&i274dist!se$7!ze-K!z6-31Q2N!t5-7Q31Q2_O3!~s%Q2?Q2PO7O;S32O;!uC$z!v/'z!v/3z!v|5!v0$20!uP&32!v|0{!s%$!ss%{!ss3{!#5{&O6!#<A0aQ1v!s/'!#Ml%`O3Q1vg00bef7Q1`f6f5O4!w>$1g00d7g00dW!u]%O2O1S33p-0i282cs!um$8S34!v4$1O1Q2GQ!sF$Q1EQ33!#Ai&35!t=$O1!x='1Q34!#;7%3!{g-G!s@%!st+35O4S37Q1^!w`&3!#;m&38!w[&!se-37O4S39Q2NQ38Q39!#;J%36Q37!s2$!t&$35Q2O!ts'!#Bp'!~I$^O4f7Q2;O8f6!|D$1f6O2Q1`Q1ug00e7f6f5!#Q9,7O;O5!vp$!{O'1!{O31v!wQ,!wU%{g00fLS3:f7!#Vf07Q3:f7!#RB/7O2ei292sxpB0129i2:3ddl!s3$:i2;3dfc!s3$;i2<3l!s@&<i2=3l!s@&=i2>1g!s1$>i2?1s!s1$?i2@3PBL!s3$@o").
Qed.
#[export] Hint Rewrite sym_ok_gz : gzk.

Lemma cb_ok_gz : forall PBL n s g lfc ldl dfc ddl sx,
  cb_ok PBL n (set_gzhead s g) lfc ldl dfc ddl sx <-> cb_ok PBL n s lfc ldl dfc ddl sx.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdGzkFbU ()) [] "##G{p%1p%2p'2g0000S10g00gjS11g00hIQ!s-$0NS12Q!sA$24S13Q!s%,0g00IhS14g00hjS15f9f7g007oS16f6f5O2S17f4f3f2f1f0O8Q!sJ%f6!s;/O2i202sxpB1120i213ddl!s3$1i223dfc!s3$2i233l!s@&3i243l!s@&4i251g!s1$5i261s!s1$6S18i271npB0127Q!u<$Q!u74jGg00jbS19Q19pB1000Q!s21g00k>S1:i281H!ss$8!sH$:!s2%O4Q14Q15f8g00kZS1;Q!uk58Q1;!ul3e!sf$0!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6Q11Q18!u9;3Hg00fLS1<f:!tJ17S1=Q1<f:!tJ07S1>g00l9S1?p-0g00lYS1@g005mS1AQ!s%$f0g009PS1Bg009nS1CO1O2Q1BQ!s03S1Dg00m6S1Eg00nXS1FQ17g00GYS1G!t_16S1HO2S1I!s_%JQ15f:f8Q1I!sK'Q1DO8Q19n010!s#$20!wM$?p-0Q1@Q1DQ1EQ1Ff6Q1G!uM06S1KO2S1LO1S1MO2S1N!t,+L!t,Ag00K1S1O!t2$4g00KkS1PQ1=Q1>g0103!v`$5!xD1>!sC$0SFS1Q!s_$>O2g00I:S1R!so+JAS1SQ1>O4O:g011ES1Tg00d7g00dW!x=$0O2O1S1UQ1KQ1Ug00:lS1VQ1?!ue$!wU'1!wA7!wK/W!v6%Q16f7f6O2S1Xf!t%$O2!so$!sF&f7Q1Gf7!uC,O6S1YO2S1Z!sn%[O3i291l!z8$9Q1T!z5$6Q1L!~/%\!s6$!tn+WQ1Ef0!t4%!sa$:1d!sa$:!sa$0Q1M!s+$!sW,f0!sR+;1z!sR$;g011c!sH$NO2!tw$\O1g012=!tF&O6!uR$7Q1KO2g013dS1]Q1Kf6f5O3O6Q1Hg00e7S1^!wp27O6!tL'JQ1NO3g0157!v1/Q1XQ1GQ1X!v31_O2S1`!uP&Q15f;f9Q1`!sK'Q1WO8S1a!s@+Z!s@2b!#3N$f0Q!yo'Q1PQ!sW-6Q1Z!wp%c!sa2dg00^TS1e!~W$2!~Q2p-0!#6&$!#5{$S1f!#5w$S!#5[%3S1h!#5o$S1i!#5b&j!u{$1O1g00ZAS1k!s~$i!s<$2O1Q1k!t'$h!s7$3!s7,g!s73f!s73!t^,!s@00!uj$VQ10O1Q14O4S1lO4S1mO4S1nO4S1oO4S1pO4S1q!v2$O1Q1e!yC$1Q1j!#6~$S1r!sk,k!s@%!u@'Q1qO4S1sQ15g00YTS1t!sd$r!sa'u!tW%Q!sj/sO4S1vg00\=S1wQ1uQ!s4$]3S1x!sR'sQ1x!t9'q!s2$!vI%p!s2$!vD%o!s2'gQ1n!s2'fQ1m!s2'!v5/l!s;$0!xt'SO4!s$23Q15O4f;Q1QQ10f;O2O8f9!s4$1f9O2Q1`Q1cg016F!t[$`!yT$!~'$!ze$yf6O2Q1cQ1]Q1_!~_$3Q1t!#9$&2i2<1v!t\$<!y#'zQ!xr&0Q12!sA%!x{00!~F'!vU$!s?%O4S1{O4S1|Q1wQ1zQ1|!v='!sl/{!ue%!sg'2!z3$`dS1}!sl&!uh%6Q1yQ1Z!xc$2Q1U!tv$=2c!#=V$=S1~!t_0U!sv'U!t_020!}y$!ub%~!xi&21!uT'!sj,20O4S22Q1wQ21Q22!u0'~Q20!s2$U!u#-Q!tz2FO4f7!wV$2f7O2Q1_Q1YQ1^f7!#3u-O7O;f6f6!x5&6O2O:O6f5f5!s8$3f5O2f4f4!s4&4O2f3f3!s4&3O2f2f2!s4&2O2Q1W!s%$Q!vj$WO2OJQ1b!s%$!#9g$bO2!yf$d!s1&!#3m-5f<f:!y<&8Q1Gf8!tw,O6O2S23f7O2!s;'!#9_+2!#9_A24!#@a$<f:Q23!sf+24O8S25f0Q25Q25!tq&25O2O9i2>5lemmapB012>f8Q1Z!t\,Q1WO7Q!#;z&Q1SQ1bO4O2O:!s;19O4O9i2?1EpB212?O6!#BW%:g0176S26f8O1!#B[5:Q!sA%!#B_]i2@2I!#D'$@!s+$7f0O!sH%7i2A3PBL!s3$Ao").
Qed.
#[export] Hint Rewrite cb_ok_gz : gzk.

Lemma compress_block_ok_gz : forall PBL s g lfc ldl dfc ddl,
  compress_block_ok PBL (set_gzhead s g) lfc ldl dfc ddl <-> compress_block_ok PBL s lfc ldl dfc ddl.
Proof. intros. cbv beta delta [compress_block_ok]. gzkf g. Qed.
#[export] Hint Rewrite compress_block_ok_gz : gzk.

(** ** the tree sends *)

Lemma sat_ok_gz : forall PBL f s g b r, sat_ok PBL f (set_gzhead s g) b r <-> sat_ok PBL f s b r.
Proof. intros PBL f. induction f as [|f IH]; intros s g b r; cbn [sat_ok]; [tauto|]. gzkf_ih g IH. Qed.
#[export] Hint Rewrite sat_ok_gz : gzk.

Lemma blc_gz : forall s g c, blc (set_gzhead s g) c = blc s c.
Proof. intros. unfold blc. autorewrite with gzsw. reflexivity. Qed.
Lemma st_calls_gz : forall s g mn cl pl cnt, st_calls (set_gzhead s g) mn cl pl cnt = st_calls s mn cl pl cnt.
Proof. intros. unfold st_calls. rewrite ?blc_gz. reflexivity. Qed.
#[export] Hint Rewrite blc_gz st_calls_gz : gzk.

Lemma send_tree_ok_gz : forall PBL f s g t mc n pl nl cnt mx mn,
  send_tree_ok PBL f (set_gzhead s g) t mc n pl nl cnt mx mn <-> send_tree_ok PBL f s t mc n pl nl cnt mx mn.
Proof.
  intros PBL f. induction f as [|f IH]; intros s g t mc n pl nl cnt mx mn; cbn [send_tree_ok]; [tauto|]. gzkf_ih g IH.
Qed.
#[export] Hint Rewrite send_tree_ok_gz : gzk.

Lemma send_tree_safe_gz : forall PBL ds t mc g,
  send_tree_safe PBL (set_gzhead ds g) t mc <-> send_tree_safe PBL ds t mc.
Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkFbU ()) [] "##5#p%1p'2g0000S10g000Ng017UQ10Q10g011E!s-%95S11f3f2g0054S12O3S13!sB$0IhS14g01:OS15f5g01;oS16g00=BS17g005mS18!sb$9PS19g009nS1:O1O2Q12O2O1S1;g007oS1<f4f1O2S1=f3f2Q12g00O4S1>Q1:O1f0!s8$1<OS1?!tt'0l9S1@g00dW!s9%O2S1Ag01<lS1B!sY$O2g01=IS1C!sH%Q!tT$=_S1Dg00A:S1EQ1DQ!s+&!s%%:O1O1S1FO1!s$,Q19!sK$!sB$O4S1GQ!sy-!sA$!sD+!sS%F!sN%Hn010!s#$2!w4%IO3g01=iS1J!sf'IO3O;Q15f5Q1;f4!uv&Q!uq&g01>FS1Kf4f3Q!wG%L!sE$!u~&Q1@Q1AQ1BQ!s>$O2Q1GQ!tF5MO3Q!tA,MO3O;S1NO2i201zpB0120Q14Q15f4Q16Q17Q18f!uA%!ww1OQ1<f3f!w3$Pf2f1!tz-Q13!ti:3!ti>QO3S1R!tl-!s7$S!v2%4Q1Of3!t6:RQ1SO;O2g00K1p-0Q14g00Kk!vk'Q!yd+!s`,1!vg-T!t|:T!t|>UO3S1V!t|-!s7$W!x0>!sv%Q1VQ1WO;f0Q1NQ1Ng00SF!u&$NO2O9i215lemma!wR$1g01?`!us'0!uu?<g00I:!us+JA!vT>K!th&O3S1X!ur:X!ur>Y!y[0YO3O;O4O2Q11Q1P!t$&g01A8!t6&f0O4O6!tg$1BWS1Zf4!sO$f1O4Q1Z!vH%f1O4O2ei221g!us$2i232mc!s2$3i241t!s1$4i252ds!s2$5i263PBL!s3$6o").
Qed.
#[export] Hint Rewrite send_tree_safe_gz : gzk.

(** ** fb_safe's stages *)

Lemma stat_ok_gz : forall PBL X g last, stat_ok PBL (set_gzhead X g) last <-> stat_ok PBL X last.
Proof. intros. cbv beta delta [stat_ok]. gzkf g. Qed.
Lemma sto_ok_gz : forall PBL ds X g buf len last,
  sto_ok PBL (set_gzhead ds g) (set_gzhead X g) buf len last <-> sto_ok PBL ds X buf len last.
Proof. intros. cbv beta delta [sto_ok]. gzkf g. Qed.
Lemma tail_ok_gz : forall PBL X g last,
  RefFlushBlk11.tail_ok PBL (set_gzhead X g) last <-> RefFlushBlk11.tail_ok PBL X last.
Proof. intros. cbv beta delta [RefFlushBlk11.tail_ok]. gzkf g. Qed.
Lemma dyn_ok_gz : forall PBL last X g mb, dyn_ok PBL last (set_gzhead X g) mb <-> dyn_ok PBL last X mb.
Proof. intros. cbv beta delta [dyn_ok]. gzkf g. Qed.
#[export] Hint Rewrite stat_ok_gz sto_ok_gz tail_ok_gz dyn_ok_gz bt_safe_gz : gzk.

