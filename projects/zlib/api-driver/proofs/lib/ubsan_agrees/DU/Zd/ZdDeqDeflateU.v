(*         (E1b(2) S6.4,           ): DEQ_DEFLATE's bridge, part 1: what every path shares.
   - [wproj]: the fields no front step (checks, pending flush, headers) and no trailer writes (window, hash chains,
     match position, sizes), with a frame lemma for each step;
   - the front twin (f1, f2, the zlib header, then S6.1's hdr_g_rel) and the tail twin (core_tail: the trailer);
   - the bad-window path of DEQ_DEFLATE (S6.2's guard_no_blocks).
   Proof style as in ZdDeqEarlyU: conversions of big model terms on the goal (on_hyp), frames over abstract states.
   r16 rider (       ,           , DEQs' 8th conjunct ZdDeqU.deq_gze as in             's env28): the one bridge
   gze_deq_gze (DeflateDeqGz.GZE <-> deq_gze); F3R / FR carry GZE on their return cases (S6.1's hdr_g_rel gives it on
   the header pass, f1 / f2's early returns keep status and gzindex, the rest end off the header states);
   deqs_frame takes the result pair's GZE. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  RefDeflateEnd1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr3 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqSend DeflateDeqCore DeflateDeqGz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqEarlyU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeqDeflateU () := KReplay.lz_vm "#%SmI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C47Corelib4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!sF<6option!sH/7Numbers7BinNums1Z00C!uUf9!uU&Lz=flush_pending!t&g>Ref!t,&Hdr3<zlib_s3_spec!v:=bool!vx4!sF-negbC56Stdlib6ZArith6BinInt1Z3eqbC!xds:ds!v5'K!wW?1K!x_A1!tht>set_last_!x'$!tl@3!sD=8positive!sK/!zR:!u;h6ZIface4Z_OK!t@D2I!|t72eq!{hi!tZ&3arr!suW2DU2Zd=ZdDeq!wa&U5wproj!{%<3fst!zcuset_status!t&t8!t&%rm!t$t;ds_strstart!#4}p;putShortMSB!#35<add!sC=lor!sC<6shiftl!z?n:Z_DEFLATED!ta=su!#55t9ds_w_bits!#3F?2!#3FF2!{[=or!#7]=leb!vin>Z_HUFFMAN_ONLY!zt{ategy!uJ>t!wru8ds_level!wSG!#9ft;PRESET_DICT!|%=modulo!x>n6wrap32!}CBr!w4ucs_adle!t$u7!yX%m!uI<4land!#8stcset!uIm!#6l+<!sz$32_ini!#:zuBUSY_STATEK!#>J:!{SX!#=S66wp_psm!suk7wp!#<%[!sv79!sv$!#=}Z!sx78wp!#Dm$!swk=wp!#Ek,!x|g7!t%&C!#N>&zlib_head!{/i!#Kp1H!t56_spec!v@k5wkeep!#QUf8GzH!tn$9gz!tx&!#G=h!#>a3gzhead!x<xgzip!x<n!#:Q0set_gzindexC!w7o8gzh_hcrc!#6HnGz;crc!#P|&!#S'<list!xVi!yW/h_extra!wJt8put_byte!vIoLz:crc!#9im!xH1tex!s|vname!s|p;gzh_commen!u{wi!t}r6gzh_os!szp=!zw+_len!#3GtEXTRA!#?d$!#8Nj8wk_gzip0!swk6wp_put!suo!#50Y!su7:wp!#7%n!#6'+E!#985_g!#[v73and!#;`u;ds_bi_vali!#H}tC!#bW+_buf_size!t3t9ds!#E#%K!vV<!#H'];!xx$EarlyU@pj!t9&!#FAc!s}/7pb!v9\!st5Hpj!w;4!#I8a!t,/J!t,9!v+m5pb_bi!wwm!{D'!uznB!s}1!#c:w<cs_avail_ou!#QHt<set!~V}:!t+&buf!#4_tset!#rCn!t'0?!t'-!u4k!#[J%7arr_se!x9u>!#6c0!u%n5wrap8!#7Ww!y3m!#_I-16!y$~ng!}@x!x,/!t-x!#^q$!#3P{!t-%tota!t-y7cs_em!#M8h!yB&9!}A$lice!z?s64!#7Ptcs!v|q:!t+&Deq5DRELh!u%oDeqGz3GZ!#K0]!#<W-3gzp!sp]!#I;02LF!sqk7f1_twi!#Njg!#`I017f1!$,66!#FJ$5False!$0G3!sC%4True00!#kX;2l!{Uo7arr_len!t=>t!#sa<pow!$%K8or!u8>3mul!$3x73no!#k{uINIT!#S=\!t&AGZIP!t&{NAME!t&z=COMMEN!v5|HCRC!#WPp2FRI!}\t59front_out00K!t,~t01!u4u26f2!u1%!#4nt27f2!#n$a!#8N-8f3g!su\!w'B>blocks_or_idle!z/k;f1_ret_keep!|/uds!#\wn!#o/&Ad!t2-Check!#8xnZ_BLOCK!syn>Z_STREAM_ERROR!$Ab<and!$-Bt<FINISH!#5Zl!uL&8Z_!t$%!u$t8cset_msg!xEoMSG_ERR!syn;Z_BUF!xB8!#=~$7f_equa!#>C86!$K=$K!v[s!$Lb1!$3[t7ds_wra!#34t9ds_metho!#[$t=ds!$%Yq!u04w!#gU|w_mask!t%yindow!t%t>!t%+!v4y7ds_prev!t#x!$&Vj!#5&0ds_ins_!z;u<ds_hash!w0y!t++bits!t+}!{Gx=!v8+hif!#^Ixblock_!$L~k!t-0?ds_match_length!v>xprev!t4%!t,tB!u6+available!wJx!t2%!wJy<ds_looka!~sx>!wG'!xOzC!v<$x_chain!t3{A!t3&lazy!y`z=ds_good!t,~nice!t,z?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4zl!~$%ode!t,xd!t,}!#;n$!t-};!t-%coun!#r-u!#D?$p!u+xheap!$;Kx!t''max!t't8ds_dep!#9Au>ds_lit_buf!#FKw;ds_sym_n!$D[i!t'0:!t'&e!$[Ovds_opt!yBx=!$9G%ic!t,x:!#C$&e!#J]t9!#Mk$e!#D#u=ds_high_wat!$REvds_self_bl!#Lfx!#T+%!t,w;!#F4&!t'{head!t'xB!$C#1!t2w7ds_slidK!#{;<1!#aG79False_i!#3EX!#lJ68gze!#lGk!#kC&:err_return!%%v<bool!$t0-!sF8!#byg!#p4,End1:d!$F/%ok!t+vD!#n73!t6Z!$'+82!$'+[!sv73F2R!srk:f2!#r#^!sy75f2_s!$R`k=f2_r!%&0'!#{&t!#y{'1!t&~2!t&~3!ymnO!#8Dt!$It'!{fm8f3g!|_$K!$em@2I4!$17%9micromega:ZM!s1';!$1L$!tW$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK!#7A<3nat!sEC1!u|N1!wDB!sr76VarMap1t03!sD@!sbA!xF7!sD,!x875Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!$m1<uni!t\?4kind!u`8!t|34K!t|L1!y_>5PExpr!z|F3Op2!xM?!uO$1!v6<8B!t\&C!yc@CZ!sT$Checker_sound!sXA=!sX0C!xs<4find!v#E1!v#I3!spE3!spI5!spE7!%7`=N0!%0G<>pow_pos_nonneg!sN<:pow!sJ&!zw<:comparison!$@R=7!sL%e!z~F7!sJF6!#:dl3!#ASk2FO!#:Rkboi!#:R%!v&D5!sJF!#>4]!$:6-<!$=7$spec_g".
Local Open Scope Z_scope.

Local Ltac on_hyp E tac := revert E; tac; intros E.

(* ===================================================================== *)
(** ** The window fields: frames *)
(* ===================================================================== *)

(** the fields no front step and no trailer writes *)
Definition wproj (s : deflate_state) :=
  (ds_window s, ds_prev s, ds_head s, ds_strstart s, ds_lookahead s, ds_block_start s, ds_high_water s,
   ds_matches s, ds_level s, ds_w_size s, ds_hash_size s, ds_insert s).

Lemma wp_put : forall s c, wproj (put_byte s c) = wproj s. Proof. intros [] c; reflexivity. Qed.
Lemma wp_status : forall s v, wproj (set_status s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_gzindex : forall s v, wproj (set_gzindex s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_last_flush : forall s v, wproj (set_last_flush s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_pending : forall s v, wproj (set_pending s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_pending_buf : forall s v, wproj (set_pending_buf s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_strm : forall s v, wproj (set_strm s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_pending_out : forall s v, wproj (set_pending_out s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_bi_buf : forall s v, wproj (set_bi_buf s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_bi_valid : forall s v, wproj (set_bi_valid s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_wrap : forall s v, wproj (set_wrap s v) = wproj s. Proof. intros [] v; reflexivity. Qed.
Lemma wp_copy_extra : forall gzh s n, wproj (copy_extra gzh s n) = wproj s. Proof. intros gzh [] n; reflexivity. Qed.
Lemma wp_crc : forall s b, wproj (crc_pending s b) = wproj s. Proof. intros [] b; reflexivity. Qed.

Create HintDb wpdb.
#[local] Hint Rewrite wp_put wp_status wp_gzindex wp_last_flush wp_pending wp_pending_buf wp_strm wp_pending_out
  wp_bi_buf wp_bi_valid wp_wrap wp_copy_extra wp_crc : wpdb.

Lemma wp_hcrc : forall gzh s b, wproj (hcrc_update gzh s b) = wproj s.
Proof. intros gzh s b. unfold hcrc_update. destruct (_ && _); [apply wp_crc | reflexivity]. Qed.
#[local] Hint Rewrite wp_hcrc : wpdb.

Lemma wp_psm : forall s b, wproj (putShortMSB s b) = wproj s.
Proof. intros s b. unfold putShortMSB. cbv zeta. autorewrite with wpdb. reflexivity. Qed.
#[local] Hint Rewrite wp_psm : wpdb.

Lemma wp_bi_flush : forall s, wproj (bi_flush s) = wproj s.
Proof.
  intros s. unfold bi_flush, put_short. destruct (_ =? 16); [|destruct (8 <=? _)]; cbv zeta; autorewrite with wpdb;
    reflexivity.
Qed.
#[local] Hint Rewrite wp_bi_flush : wpdb.

(** split every boolean test in the goal (each branch keeps the window fields) *)
Local Ltac ifs :=
  repeat match goal with
  | |- context [if ?b then _ else _] => lazymatch b with true => fail | false => fail | _ => destruct b end
  end.

Lemma wp_flush : forall s, wproj (flush_pending s) = wproj s.
Proof. intros s. unfold flush_pending, tr_flush_bits. cbv zeta. ifs; autorewrite with wpdb; reflexivity. Qed.
#[local] Hint Rewrite wp_flush : wpdb.

Lemma wp_puts : forall cs s, wproj (puts s cs) = wproj s.
Proof. induction cs as [|c r IH]; intros s; [reflexivity|]. cbn [puts]. rewrite IH. apply wp_put. Qed.
#[local] Hint Rewrite wp_puts : wpdb.

(** a step's result keeps the window fields *)
Definition wkeep {A} (s : deflate_state) (r : deflate_state * A) : Prop := wproj (fst r) = wproj s.

Local Ltac wp_fin := cbv beta iota; cbn [fst]; autorewrite with wpdb; reflexivity.

Lemma wk_zlib : forall s, wkeep s (deflate_zlib_header s).
Proof. ltac2:(KReplay.run1z (kr_t_ZdDeqDeflateU ()) [] "#$y5p%1p%2p%3p%4p%5p%6p'2g0000S10g001QS11g001oS12Q!s9$2OS13g0031S14O1O2S15g003OS16g004kf0O1O1!sS%6KS17Q!sG$6kS18g007IS19g007fS1:f0O1g009BS1;O2!s2%`S1<Q10Q13Q14!s9$:@S1=f0g00;`S1>g00<>S1?O1O2g00<cQ14g00=EO2S1@O4Q!sf0!s^$>US1A!s5$O4n010!s#$20000i201spB2120S1B!ty%?7S1CQ12!s%Ag00?QS1DQ1DO2!s'&4!s'MS1Eg00@`S1Fg00AnS1G!u+0O3O1Q1Ff1O1O3i211ppB0121Q18Q19Q1:Q!w6$BKS1Hg00CgS1IQ17!sj$8Q!w%$EAS1Jg00F^S1K!u~$H8S1L!sL$4!sn'Jf0O1Q!wE+HUS1MQ1Mg00I2S1NQ1Lg00IRS1OQ1Ng00JhS1Pg00KES1Q!x-&L`S1Rg00M>S1SQ!s%&?O1O1S1TO1S1UO1S1VO2Q1RQ!s8%WO2O2Q!s:%N!t`%g00McS1Xg00N@S1Yg00N]S1Zg00P7S1[!yo$2g00QTS1\g00R1S1]!u5%R!tA/^!t&%;!u_'\Q!sM/g00SKS1_!sU&O1S1`!th&?O1!sZ'9!sZ+!sC$^!sF$!sZ'S1a!y\1!s4?!sh$O2S1bg00T0S1cO2Q1b!sK-101S1dQ1P!t3'!s%+!tp&O1S1eO1S1fg00UMS1gQ1dQ1fO2!s$%S1h!x2+Q1K!s%$hg00UmS1ig00W?S1jg00W_S1kg00Y9S1lQ1h!t$%m!v]'U!s6%nO2!w/&ZRS1oQ!sG&_!s%Ce!t{'!s$3S1p!wX%h!uk3qg00[0S1rQ1lQ1q!yc$\LS1sO2!tO$]gS1tO2O1S1u!uX+S1v!wl$7Q1CQ1EQ1FQ!|J0!s@$5f0!~f1Q1=Q16Q1HQ!|61Q1JQ1Kf2Q!|#52!tA-wQ!{}$!zk$LQ!{s$!ww$Q!sL%!{-$!{:6Q1XQ1YQ1ZQ1[f!vu$!zM&!s\$!zg82!z3+!zP62!zP/!zCWxQ!z>%x!wQ3y!uE$fQ1gQ1y!yr0z!yr4zQ1iQ1jQ1k!w~$z!xS%{Q!yQ'Q1oQ1{Q!xe'z!t:3|Q!x`&|O1Q!x[%Q!xV'}Q1>!{_%2Q!#7t4Q1}Q!#7p6101!#6/&2O1O3f!xL11!xL61!uM-!xI:1!xIL1!xI-1!xI<1!xI?1!xIc~!xI&~!w5220!xI,20!xI-!uw+S21!|`B!|XAf0!y0'Kf3!w163!w1E3!w1L3!w1-3!w1+S2!w443!w4?3!w4b23!w4%23!w434!w4-4!|W/25!|E025!|E$26!|E026!|E'25!t$37!|E&27O!|E328!|E2!{t'3!{t'w!xP\!xH'4!xH+f0!x6<4!x66S29!x994!x9-4O!|D;4!wq&S2:!x984!x9c;!x9&;!w73<!x9-<!x90=!x91=O1S2>O1S2?!x<1?!x<&S2@!x''@!x'5A!x':4!x'&22!x'd5!wo$!w{:5!w{8B!w{+f0!wZ35O!|j>!sC'S2C!wZ\D!wZ$S2E!wI-E!wI0F!wI1FO1S2GO1S2H!wI1H!wI+I!wI'I!wI5J!wI:5!|N'1!w@'!{~:!vy$!{O&;!u=+K!u=&L!u=-L!u=+S2MO2S2N!u@1NO1S2OO1S2P!u@&S2QO2S2R!uF$P!uF$S2SO2S2T!uI'T!uI&S2UO2S2V!uO$S2WO1S2XO1S2Y!u6$CQ1Ef0!uO+!#Jq$S2Z!uV,!sY%[Q!s:0VO1S2\!s:1TO1S2]!s:1RO1S2^!s:1!uE$_!s:/!}h$2Zg00_CS2`!s;,O2S2aQ2_g00_]S2bf4Q2MO2O6S2cQ2^Q2bQ2NQ2QO2O6Q2]!s6$RQ2S!s6%\g00`lS2dQ2TQ2U!s;%[g00b<S2eQ!v2&O6Q2Yg00cNS2f!ud$O6S2g!xI$=Q2X!xv,S2hO1g00d_S2i!s@0O6!}@I2h!~,5S2jeQ!s&$:!~3d6!~3?6!~38k!~30!}s66O!#6LJ!{K+l!{K&m!{K-m!}b0n!{H1nO1S2oO1S2p!}b1p!}b+q!{?'q!}b5r!}b:6!}bE!#5],!#56%!uy'!uB&s!uB&t!uB-t!}g-uO2S2v!uE1vO1S2wO1S2x!}g+yO2S2z!uK$x!}g&{O2S2!#Fy&2!#Fy&S2}O2S2~!}g%30O1S31O1S32!}g26!}g-33!u[,!sY%4Q!s:/2~O1S35!s:1|O1S36!s:1zO1S37!s:1vO1S38!s:/f5O1Q33Q!}b+5!|-$39Q38Q2bf5Q2u!}]$3:Q37!}M$vQ2y!|7$36!s6$zQ2{!s6%5Q2dQ2|Q2}!s6%4Q2eQ!uv&O6Q32Q2f!uK$O6S3;!}N&31!}N-3<O1Q2i!s;0!}IK3<!#8,4S3=eQ3=eQ2C!}Id7!}I?7O!#Fc=f0!}%7!zW'3>!zW%3?!zW,3?!|s/3@!zT03@O1S3AO1S3B!|s03B!|s'3C!zK&3C!|s43D!|s:7!|sE!#4E,!#3v%^!u=+E!u=&F!u=-F!|n,3GO2S3H!u@1HO1S3IO1S3J!|n'3KO2S3L!uF$J!|n%3MO2S3N!uI'N!|n'3OO2S3P!|n&QO1S3RO1S3S!|n27!|n/T!|n-!sY$UQ!s:0PO1S3V!s:1NO1S3W!s:1LO1S3X!s:1!uE$Y!s:/f6O1Q3T!|n,6!{N%ZQ3YQ2bf6Q3G!|n%[Q3XQ2bQ3HQ3K!|>%W!s6$LQ3M!s6%VQ2dQ3NQ3O!s6%UQ2eQ!uv&O6Q3S!|n$Q!|n%\!|n'R!|n/]!|n&R!|nV]!#794S3^eQ3^e!yJQa!yJ+_!yJ&`!yJ-`!yJ-aO2S3b!yJ1bO1S3cO1S3d!yJ+eO2S3f!yJ$d!yJ&gO2S3h!yJ'h!yJ+iO2S3j!yJ&kO1S3lO1S3m!x81!s?$n!s:1jO1S3o!s:1hO1S3p!s:1fO1S3q!s:1!u'$r!y073ZQ3r!xy&a!xy%sQ3q!xi$bQ3e!xI%p!s6$fQ3g!s6%o!xy$hQ3i!s6%n!xy$j!xy+m!xy$k!xy%t!xy'l!xy/u!xy&l!xyVu!xy7veQ3vei221bn0112201!#N,$pB2122!s:K!#M&k2D!#>$,D!#6O/w!yi1wO1S3xO1S3y!#6O0y!#6O'z!y`'z!#6O4{!#K$a2K!tw-K!{e-|O2S3}!tz1}O1S3~O1S40!{e'41O2S4!u$$40!{e%43O2S44!u'&44!{e'45O2S46!{e%47O1S48O1S49!#IP/!s?%:!s:16O1S4;!s:14O1S4<!s:1!t`$=!s:0!u'$4>!#JH5Q2aQ4>Q2bf4Q3|!{e$4?Q4=!{U$}Q4!zS%4<Q2bQ42Q43!s6%;Q2dQ44Q45!s6%:Q2eQ!uM&O6Q49Q2f!u<$O6S4@!{e&4!#Y@,S4A!{e%!s;/!{eK4A!#Is54BeQ4B!#Isl2l!y'-l!z|/4C!y$04CO1S4DO1S4E!z|04E!z|'4F!xw'F!z|44G!#HBa2s!tw-s!z|,4HO2S4I!tz1IO1S4JO1S4K!z|+LO2S4M!u$$K!z|&NO2S4O!u''O!z|+PO2S4Q!z|&RO1S4SO1S4T!#Fe/!s?%U!s:1QO1S4V!s:1OO1S4W!s:1MO1S4X!s:1!u'$Y!#G]639Q4Y!#GN$4H!z|%ZQ4X!zl$IQ4L!zL%W!s6$MQ4N!s6%V!z|$OQ4P!s6%U!z|$Q!z|+T!z|$R!z|%[!z|'S!z|/\!z|&S!z|V\!#GN54]eQ4]!#GNl3>!#=h,>!z|0^!y$1^O1S4_O1S4`!z|1`!z|+a!xw'a!z|5b!#FKa3!#\u,3!#\u+S4cO2S4d!tz1dO1S4eO1S4f!z|+gO2S4h!u$$f!z|&iO2S4j!u''j!z|+kO2S4l!z|&mO1S4nO1S4!#?90!s?%!#?904lO1S4!#?904jO1S4!#?9/Q4hO1S4s!s:1!u'$t!#?a94t!#?a$4c!z|%uQ4s!zl$dQ4!#?Q$4r!s6$hQ4!#?Q$4q!z|$jQ4k!s6%p!z|$l!z|+o!z|$m!z|%v!z|'n!z|/w!z|&n!z|Vw!#?a54xeQ4x!#E\D3_!x[-_!x[-yO2S4!#uR04zO1S4{O1S4|!x[+}O2S4~!x[$|!x[%50O2S51!x[&51!x['52O2S53!x[%54O1S55O1S56!wc0!s?%7!s:13O1S58!s:11O1S59!xG1~O1S5:!s:1zO1S5;!x[:5;!x[&y!x[$5<Q5:!xK$zQ4!#Ta$59!s6$~Q50!s6%8Q2dQ51Q52!s6%7Q2eQ!uM&O6Q56Q2f!u<$O6S5=!x[&55!x[-5>!x[%!s;/!x[K5>!x[65?eQ5?e!#E9^!#EM7!#pV\2=Q1rQ2>!#4J15@!#4J9!#lkd2F!t@$G!t@3A!#E`S2N!sp$O!zt&BO2S5C!zt&DO1S5EO1S5F!#CU/!s?%G!s:1CO1S5H!s:,!#g?$2cQ5HQ2dQ2NQ5B!yJ%G!yZ$C!yZ+F!yZ$D!yZ%I!yZ'E!yZ/J!yZ&E!yZVJ!#C355KeQ5K!#C3^2n!vV$o!wH3L!#B+S2v!sp$w!wH&MO2S5N!wH&OO1S5PO1S5Q!#?y/!s?%R!s:1NO1S5S!s:,!#`x$3:Q5S!wH$vQ5!#VG$5R!wH$N!wH+Q!wH$O!wH%T!wH'P!wH/U!wH&P!wHVU!#?W55VeQ5V!#?W^3@Q1rQ3A!wH3W!#>PS3H!sp$I!wH&XO2S5Y!wH&ZO1S5[O1S5\!#780!s?$]!s:1YO1S5^!s:,!#[R$3[Q5^Q2dQ3HQ5X!w8%]!wH$Y!wH+\!wH$Z!wH%_!wH'[!wH/`!wH&[!wHV`!#6F6aeQ5a!#;{63b!v-$c!v-&bO2S5c!v-&dO1S5eO1S5f!ur1!s?$g!s:1cO1S5h!v--r!v-$sQ5h!v-$bQ5b!uv%g!v-$c!v-+f!v-$d!v-%i!v-'e!v-/j!v-&e!v-Vj!v-7keQ5ke!#Wa~!#Wa=3w!w:$x!{43l!#7xS3}!sp$~!x+&mO2S5n!x+&oO1S5pO1S5q!#7d0!s?$r!s:1nO1S5s!s:,!#To$4?Q5s!x+$}Q5m!wt%r!x+$n!x++q!x+$o!x+%!#\l&5p!x+/!#\l%!s;/!x+Lu!#7x6veQ5v!#7x^4CQ1rQ4D!wH3w!#7xS4I!sp$J!wH&xO2S5y!wH&zO1S5{O1S5|!#7d0!s?$}!s:1yO1S5~!s:,!#Q;$4ZQ5~Q2dQ4IQ5x!w8%}!wH$y!wH+|!wH$z!wH$60!wH'!#]?,S61!wH&{!wHU61!#7x562eQ62!#7x^4^!vV$_!wH263!#7xS4d!sp$e!wH%64O2S65!wH%66O1S67O1S6!#H20!s?%!#H2065O1S6!#H2,!#M_$4uQ6:!wH$dQ64!vV$69Q2eQ!t3&O6Q68Q2f!sz$O6S6!#uC&67!wH/!#uC%!s;/!wHL<!#4p56=eQ6=!#7x64z!v-${!v-&>O2S6?!v-&@O1S6AO1S6B!ur1!s?$C!s:1?O1S6D!s:,!#K2$5<Q6D!v-$zQ6>!uv%C!v-$?!v-+B!v-$@!v-%E!v-'!#F/,S6F!v-&A!v-VF!v-7GeQ6G!#JHs!#8H8!$A^O28!$F&+!u&'!$<~X2A!sp5!#J~X2J!sp5!#9\&2g!sjJX!t\:S6HeQ6H!#7FR2r!sv5!#6v&3;!sjI31!uN:S6IeQ6I!#4`R3D!sv5!#48&3\!sjJR!uN:S6JeQ6JeQ3t!spJl!sp<KeQ6K!#@^~!#@^23{!yX=4@!sjI48!yX<LeQ6L!yXS4G!yX=4[!sjJS!yX<MeQ6M!yXS4b!yX=4v!sjJn!xf<NeQ6NeQ5=!spI55!sp<OeQ6O!#Y`~!#Y`F5@!#58j5A!z^=5I!sjJE!z^<PeQ6P!z^S5L!z^=5T!sjJP!z^<QeQ6Q!z^S5W!z^=5_!sjJ[!yl<ReQ6ReQ5i!spJe!sp<SeQ6S!#58~!#5825l!yX>!#7XI5p!yX<TeQ6T!yXTw!yX=60!sjJ!#7`:S6UeQ6U!yXS63!yX=6!#=NI67!xf<VeQ!s&$E!spJA!sp<WeQ6W!#DP~!#DP'!#5`8!u5:7Q15Q1v!u>21=Q1u!#Lz1!sI3u!ua,!$WZ0!uo'0O1O3e!tH<B!sN1g00f5S6X!$r,%gU!s>$6g00iA!s['f0Q!sG%O3epB0120o").
Qed.

Lemma wk_gzip0 : forall s, wkeep s (deflate_gzip_header s).
Proof. intros s. unfold wkeep, deflate_gzip_header. cbv zeta. ifs; wp_fin. Qed.

Lemma wk_gzipg : forall gzh s, wkeep s (deflate_gzip_header_g gzh s).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqDeflateU ()) [] "#1Lcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp'2g00jOg0000S10g007IS11g00khf0O1g009BS12O2g006KS13Q13g00iAS14g002OS15g0031S16O1f2!sE%1oS17Q10Q15Q16O1O2f0g00mCf2!sz%`S18!sF-g00BKS19g00ncS1:Q13Q!t\$6kS1;Q11g010@S1<f3O1Q12O2O1S1=g011VS1>Q15g0130S1?!su$!sb$13PS1@f3O1g014gS1AQ!s%Cg00CgS1Bf3g00[0S1Cg00Y9S1D!sm&6AS1EO!v+%L`S1Fg00SKS1GQ!s%'g00<>S1HO1!s$%S1IO1S1JO2Q1F!sI+M>S1K!s4$K!s%'!sX$S1LO1S1M!sd'O1S1N!sa&MO1S1OO2S1Pg00H8S1QQ!s%,3Q16Q!vI'7ZS1Rf4!vI-S!si$H!s8$n010!s#$20000!sa/Q1<!s\0T!s\$!tk,U!sd4O2S1V!x4$!w@'6Q1@!sk%FQ!uD%WQ12i201xi211ln1011!sb$21012100O2!sg1g0190S1X!sl%OQ12!sZ5S1Y!s]6:FS1Z!tK+K!vR$O1S1[!sj:\!x9&ZRS1]g01;_S1^!sf+!xC+I!wS,_O2S1`O2Q1]g00W?S1aQ!sY'OO2Q!sG%b!sG$Q!sB-[!sB+c!sB4F!xt-GQ!yQ,O1S1d!s^+eO2S1f!wt'1g00R1S1gQ1fO1S1h!u$'L!s^%iO2Q1U!sT%g00McS1jg00N@S1kg00N]S1lg00P7S1m!si$!u~$QTS1nQ1hQ1UO2O2Q!x%$!x_1!s401!v#&1=5S1o!uD%!t{$p!s?'>IS1q!s?+!uq,q!vQ1O2!}RCBf2Q1CQ1Df2O1Q!};%Q!|e%!|/$!sp$!{w9Q1R!#3=,!{oD=Q!{N8!{K5!sz$W!yq8!sU5X!sU%O!sUJZ!sU%!zw9!vg+^!sL%!vx0!s:&!vx/!s?0[!s?;!z%'O2S1r!y~+Q1gQ1rO1S1sQ!yl0Q1jQ1kQ1lQ1m!sH$O2Q1nQ1s!ySQQ1o!u;-S1t!ue/112101S1u!x&$Q1u!sg-10!x@%g01?dS1v!{#$>US1w!#9h$4!t;23f0g01AAf1O1Q1@!y]%!w;+O1S1x!s6-g00?7S1yQ17!s%Ag00?QS1zQ1zO2!s'&6!s'MS1{g00@`S1|g00AnS1}!#;],Q!#;k/Q19Q!#;a&Q1TQ1>!yL00f0!|SC!|Y'4!|Y&!}:$!|Y7S1~!|\?5O!|\DS2!#9P3!s\,S21!|sGf!|nP!t,$!#8|922!sX5Z!sX%!#8j923!|t-5!z_&S24O!|E-!t@%O!#7H%25!sB4!#8D'26!sB4!#8$'27O2S28!}$028O1S29!}$>28!}$'29!}$U!uG,:!s:&q!s:+!tx,q!uX1O!#7K:P!y?-!#>K1f0!x1?YO2Q!#<s$Q!#<C$bO2Q!#;h$eO2S2;!v31;O1S2<!v3?;!v3+<!v3PpO2!#3~52=!#3~$2=!#3~5Q1vO2Q!#3t'O3O1Q1|f3O1O3f0!uy+21!tv$3Q1yQ1{Q1|Q!~@Jf0!~?$A!s%FBf6!~/&!sj$!~/82>!~/?7O!#;eIf0!}o7S2?!w0$O!}M6!t%$!#;=L!sU$!}J;@!}J-7!{%+AO!|j-7!zp/S2B!sB4!}J,C!sB4!}J,DO2S2E!z=1EO1S2F!z=?E!z=+F!}JU!uG,G!s:&q!s:+!tx,q!uX1O2S2H!zd&H!zdM6!zd'!xo'6!xo+S2I!zpV!zhL7!zh&!u<$EO2S2JO2S2K!zn$S2L!zq$S2M!zt&N!zt5f0!#9k=O!w>$S2P!zL:8O!#8s=Q!sX5Z!sX%!zO;R!zO-8!x-+S!yo/8!wu/S2T!sB4!zO,U!sB4!zO,VO2S2W!zO1WO1S2X!zO?W!zO+X!zOU!uG,Y!s:&q!s:-Z!t{,q!u[3!uI$2!s'+!zA87!zA'!#3%%!#B\-!z9y8!z9&!t{$!z9$\O2S2]!z9&^!z9&_!z9&`!z91!z1'!yu$a!yu$S2b!#;44!ys;cO!ys69O!ys>d!ys-9!w>+e!y;/9!w>1f!sB4!ys,g!sB4!ys,hO2S2i!ys1iO1S2j!ys?i!ys+j!ysU!uG,k!s:&q!s:-l!t{,q!u[3mO!ysE8!#<t11Zf:O!y{~!y{,;!y{&;O!y{'nO2S2o!y{&p!y{&q!y{&r!yu&2b!s7&s!yh5!y6;t!y6-<!vY+u!xV/<!vY1v!sB4!y6,w!sB4!y6,xO2S2y!y61yO1S2z!y6?y!y6+z!y6U!uG,{!s:&q!s:-|!t{,q!u[3}O!y6E;!y63!#RF$!xE=<!xE&<!xE+~O2S30!xE%31!xE%3!#BK%33!xB$s!v~$S3!#JS&^f=!u8'3!#JK/=!u8036!sB4!wm+37!sB4!wm+38!#CG$!wX$!#=X|>!v%&>!v%'39O2S3:!v%&;!v%&<!v%&=Q34O2S3>!uy&?!uy+?O2S3@!uD,?!u|1AO2S3B!sE2!v#,CO2S3D!sE2!v&,!tg$F!#F3/!z`43F!#W\'g!s3$!zeU!uD,!#C;+!s:,H!ws,q!uU3IO!zeE>!ze%g001QS3J!x;'!wtO=!wt&=!wt+KO2S3L!wt&M!wt&N!wt&O!wt&P!wt&>!uB+QO2S3R!w6,>!uE1SO2S3T!sE2!wt,UO2S3V!sE2!wt,WO2S3!#@1$S3Y!vz&!tJ,ZO2S3[!v}&!s=,\O2S3]!w$,!ta2^O2S3_!v~$S3`!s-&aO1S3b!vh$yQ1{f0!w-+i221ppB0122S3cQ!w5+3`O1S3dQ!s:0_O1S3e!s:1]O1S3f!s:1[O1S3g!s:1YO1S3h!s:1XO1S3i!s:1VO1S3j!s:1TO1S3k!s:1RO1S3l!s:1PO1S3m!s:1OO1S3n!s:1NO1S3o!s:1MO1S3p!s:1LO1S3q!s:/!yh$3cg00_CS3r!s;,O2Q3qg00`lS3sf=Q3KO2O6Q3pg01BRS3tQ!z<&O6Q3oQ3tQ!zD&O6Q3n!s6$!zL%O6S3uQ3m!s9$!zW%O6Q3l!s6$PQ3Q!s6%k!s6$RQ3S!s6%j!s6$TQ3U!s6%i!s6$VQ3W!s6%h!s6$!#G6%6Q3g!s6$YQ3Z!s6%f!s6$[Q3\!s6%e!s6$]Q3^!s6%dg01CaS3vQ!ys&O6Q3bg01E0S3wQ!z$&O6!}a$9Q3a!~;$S3xO1g00b<S3y!s;'O6!#7IH3x!~z5=O1O3S3zeQ3ze!#5,0X!#5,-X!#5,,!#8c|?!#3m%?O!#W#:3{Q!#;O,@!}{+!#=a,!s=&!}x,}!sB4!#3X+~!sB4!#3U'40!uc&!#\m+!#P504!#7g+!tW+4!#B'&q!s:-3!t3,q!tk24!uC$!#7gA?!#?N%!#7b=3F!#Jj$45Q3GO2S46Q3HO2S47Q3IO2S48!#4h$49!s-&:O1S4;!sv$!#4p+!t7$!#4k%4<!t>,49O1S4=Q!s:08O1S4>!s:17O1S4?!s:16O1S4@!s:15O1S4A!s:03FO1S4B!s:1DO1S4C!s:1BO1S4D!s:1@O1S4E!s:1>O1S4F!s:1=O1S4G!s:1<O1S4H!s:1;O1S4I!s:1!vP$J!s:/f>O1!s6$r!s6,O2Q4JQ3sf>Q39!}R$4I!~Y$:!#4\&4H!s6$;!#4\&4G!s6$<!#4\&4KQ4F!s9$=!#4\&4E!s6$>Q3?!s6%D!s6$@Q3A!s6%C!s6$BQ3C!s6%B!s6$DQ3E!sy%LQ4A!s9$!y=%O6Q4@Q3tQ!yE&O6Q4?!s6$!yM%O6Q4>!s6$!yU%O6Q4=Q3vQ!y]&O6Q4;Q3wQ!ye&!#4U'4:!#4U$4MO1Q3y!s6'!#4PJ4M!#@L9S4NeQ4Ne!{iC!{A$O!{i&P!{i&Q!{i&R!sF&S!s-&TO1S4U!zW1SO1S4V!s:1RO1S4W!s:1QO1S4X!s:1PO1S4Y!s:1OO1S4Z!s:,!{G%4LQ4Z!wV'!vn&Y!w6$O!wV+X!s6$P!wV+W!s6$Q!wV+V!wV$R!sf+U!wV$S!wV2T!wV&[!wV&T!wVQ[!wV<\eQ4\ei231bn0112301!#ag$pB2123!s:7i242l1pB0124f0O!#MFE:!#8^%:!#8^%S4]O2S4^!#EM$4_!#EM$4`!#8j$4a!#MF&!xM$!$%u&^!#SL$_O2S4!$%m/;!#700d!sB4!#8u'4e!sB4!#8u+f!#MF{33Q4bO2S4gQ35O2S4hQ36O2S4iQ37O2S4jQ38O2S4k!#Kh@4k!#=a,4kO!#KhU!#Q%'4!#YK&q!s:-m!v=,q!#Q=14nO!#;#D<!#;#D!s%22r!v9&oQ2uO2S4pQ2!{O$qQ2wO2S4rQ2xO2S4!$#/$S4tQ2{O2S4uQ2|O2S4vQ2}O2S4w!yD&x!s-&yO1S4z!tU$!#;^+<!#;^-{!~=-xO1S4|Q!s:0wO1S4}!s:1vO1S4~!s:1uO1S50!s:1tO1S51!s:1sO1S52!s:1rO1S53!s:1qO1S54!s:1pO1S55!s:1oO1S56!s:02!sv$7!s:1!sv$8!s:1!sv$9!s:1!sv$:!s:/!|0$4{!#;^+!#vO$5:Q3sf;Q2nO2O6Q59Q3tQ!#]j%O6Q58!s6$p!#;^&57!s6$q!#;^&5;Q56!s9$!xj%O6Q55Q3tQ!xr&O6Q54!s6$!xz%O6Q53!s6$!y&%O6Q52!s6$!y2%O6Q51!s6$!$,C%6Q50!s6$!yB%O6Q4~!s6$!yJ%O6Q4}!s6$!yR%O6Q4|Q3vQ!yZ&O6Q4zQ3wQ!yb&!#7'+y!#7'$5<!#7'%y!#7'O5<!#\h9S5=eQ5=!#I,04s!~J/sO!#I,z3O!wK$Q3QO2Q3SO2Q3UO2Q3WO2Q41O2Q3ZO2Q3\O2Q3^!~aF=!~aE4k!#Fb$5>Q4lO2S5?Q4mO2S5@Q4nO2S5A!}z%5B!s-&CO1S5D!sv$!~&,=!~&-5E!t>,5BO1S5FQ!s:0AO1S5G!s:1@O1S5H!s:1?O1S5I!s:1>O1S5J!s:04kO1S5K!s:1jO1S5L!s:1iO1S5M!s:1hO1S5N!s:1gO1S5O!s:033O1S5P!s:12O1S5Q!s:11O1S5R!s:10O1S5S!s:/f<O1!s6$r!s6,O2Q5SQ3sf<Q2~!|G%RQ3tQ!#cO%O6Q5Q!s6$1!~&+P!s6$2!~&+TQ5O!s9$3!~&+N!|j$!#;1$O6Q5M!s6$!#;9$O6Q5L!s6$!#;A$O6Q5K!s6$!#;I$O6S5UQ5J!s9$k!#Fb&5IQ3tQ!yE&O6Q5H!s6$!yM%O6Q5G!s6$!yU%O6Q5FQ3vQ!y]&O6Q5DQ3wQ!ye&!~,+5C!~,&V!~,%!s6&!~,LV!#;F9S5WeQ5We!{iC!{A$X!{i&Y!{i&Z!{i&[!sF&\!s-&]O1S5^!zW1\O1S5_!s:1[O1S5`!s:1ZO1S5a!s:1YO1S5b!s:1XO1S5c!s:,!{G%5UQ5c!wV'!vn&b!w6$X!wV+a!s6$Y!wV+`!s6$Z!wV+_!wV$[!sf+^!wV$\!wV2]!wV&d!wV&]!wVQd!wV<eeQ5ee!#F]L51o!#pp$501!$1v'!sC$5i262l0pB0126!#Fz$!#~R%!#sR~!#sR$9!#Gk%9O!#Gk%5fO2S5g!#Gk$5h!#Gk$5i!#Gk$5j!#sR,!yY$kQ!#s&/:O!#C|%5!#v],!s=&!#C|'5m!sB4!#Gs'5n!sB4!#Gs'5oO2S5p!#s&/5pO1S5q!#s&=5p!#;:&5q!#FYT!uG,r!s:&q!s:-s!t{,q!u[3tO!#:vD9!#s&F!#L$$5k!#rH$5uO2Q4cO2Q4dO2Q4eO2Q!#K+~3Q5uO2S5v!#K+$5w!#K+$5x!#K+$5y!#K+$5z!#K+@5z!#?`,5zO!#K+O4lO2!~e$Q!#JO|!u\%{!#JO$5|!#JO$5}!#JO$5~!#JO$60!#JO$61!#JO$62!#JO$63!#JO$64!{}%65!s-&6O1S6!#Ga065O1S6!#Ga064O1S6!#Ga063O1S6!#Ga/Q62O1S6;!s:11O1S6<!s:10O1S6=!s:05~O1S6>!s:1}O1S6?!s:1|O1S6@!s:1{O1S6A!s:,!#J,$5;Q6AQ!#HC$5!#H3$6@Q3tQ!vf&O6Q6?!s6$|!#HC&6>!s6$}!#HC&6=!s6$~!#HC&6<Q3tQ!w-&O6Q6;!s6$1!#HC&6:!s6$2!#HC&69!s6$3!#HC&68Q3vQ!wN&O6Q67Q3wQ!wV&!#8d'66!#8d$6B!#8d$!s6&!#8dJ6B!#HC:6CeQ6C!#HC060!{a-60O!#HC}!~{$!#HC~!#HC15z!#HC$6D!#?X$6E!#?X$6F!#?X$6G!{n&!$>>$S6IO1S6!#Fu06HO1S6!#Fu06GO1S6!#Fu06FO1S6!#Fu06EO1S6!#Fu06DO1S6!#Fu05zO1S6!#Fu05yO1S6!#Fu05xO1S6!#Fu05wO1S6!#Fu/Q5vO1S6T!#@d,!t&$5TQ6TQ!#F7$!{v'S!{F$v!#F7&6R!s6$w!#F7&6Q!s6$x!#F7&6P!s6$y!#F7&6UQ6O!s9$z!#F7&6N!{Y$D!#A_&6M!s6$E!#A_&6L!s6$F!#A_&6K!{y$G!{y+J!{y$H!{y2I!{y&!#F7%!s6&!{yL!#F7;6WeQ6!#F7@5z!y5&!#F7%6!#F7%6!#F7%6!#F7%6!#F7%6]O1S6!#F706\O1S6!#F706[O1S6!#F706ZO1S6!#F706YO1S6!#F706XO1S6!#F7,!yU%6UQ6c!wV'!vn&b!w6$!#F7'6a!s6$!#F7'6`!s6$!#F7'6_!wV$!#F7'6^!wV$!#F716!#F7%6!#F7%6!#F7P6!#F7;6eeQ6!#F7L!#El-!#@+6!$?j$5!#KA%6fO2Q2eO2Q2!s0$gO2Q2h!#@+{4aQ6fO2S6gQ4cO2S6hQ4dO2S6iQ4eO2S6jQ4!sF$!#d2A6!#d2-6!#d2W!#gm'6!#d2+!s:,!#d2/!#h%06!#@aF:!#@aS5j!v9&oQ5!|b$pQ5!|b$qQ5!|b$rQ5oO2S6!#d2%6tQ5rO2S6uQ5sO2S6vQ5tO2S6!#d2%6!#d2%6yO1S6!#d22:!#Y-,6!#?o-xO1S6|Q!s:0wO1S6}!s:1vO1S6~!s:1uO1S70!s:1tO1S71!s:1sO1S72!s:1rO1S73!s:1qO1S74!s:1pO1S75!s:1oO1S76!s:05jO1S77!s:1iO1S78!s:1hO1S79!s:1gO1S7:!s:/f9O!u:%r!s6,O2Q7:Q3sf9Q5f!~G$79Q3tQ!#NJ%O6Q78!s6$h!#Y-&77!s6$i!#Y-&7;Q76!s9$!xj%O6Q75Q3tQ!xr&O6Q74!s6$!xz%O6Q73!s6$!y&%O6Q72!s6$!y2%O6Q71!s6$!#d2'70!s6$!yB%O6Q6~!s6$!yJ%O6Q6}!s6$!yR%O6Q6|Q3vQ6!#d2'6zQ3wQ6!#d216!#d2%7!#d2%6!#d2P7<!#Mp9S7=eQ7!#d216!#d2-6!#d2|2r!wK$Q2uO2Q2vO2Q2wO2Q2x!#Bm&2{O!#FE$Q!$D>O!~a>6!#d2%7>Q6lO2S7?Q6mO2S7@Q6nO2S7!#d2%7!#d2%7CO1S7!#d22;!~&-7!#;X,7BO1S7FQ!s:0AO1S7G!s:1@O1S7H!s:1?O1S7I!s:1>O1S7J!s:06kO1S7K!s:1!}2$L!s:1!}2$M!s:1!}2$N!s:1!}2$O!s:04aO1S7P!s:1`O1S7Q!s:1_O1S7R!s:1^O1S7S!s:/f:O1!s6$r!s6,O2Q7SQ3sf:Q4]!|G%RQ3tQ!#z;%O6Q7Q!s6$_!~&+P!s6$`!~&+TQ7O!s9$a!~&+!#C~$!#;1$O6Q7!#C~$!#;9$O6Q7!#C~$!#;A$O6Q7K!s6$!#;I$O6S7UQ7J!s9$!#d2'7IQ3tQ!yE&O6Q7H!s6$!yM%O6Q7G!s6$!yU%O6Q7FQ3vQ7!#d2'7DQ3wQ7!#d217!#d2%7!#Dy%7!#d2P7V!#;F9S7WeQ7!#Dy@6!#?o%7X!{i&Y!{i&Z!{i&!#Dy%7!#Dy%7]O1S7^!zW1\O1S7_!s:1[O1S7`!s:1ZO1S7a!s:1YO1S7b!s:1XO1S7c!s:,!{G%7UQ7c!wV'!vn&b!w6$X!wV+a!s6$Y!wV+`!s6$Z!wV+_!wV$!#Dy'7^!wV$!#Dy17!#Dy%7!#Dy%7!#DyP7d!wV<eeQ7!#DyL!#d,:!s>;!$_^~!#F8'!s%,2!#A?$7f!#6C%gQ2cO2Q!$]z%!#FS5S7h!#bj/7hO1S7i!#bj=7h!#9r&7i!#E9N2kO2Q2lO2Q!$\I~!$\IY!$[g'7g!#gL$7j!#g;&!#;B5S7k!vS1kO1S7l!vS?!#Hk'7l!vSP!#<NX!#eb?!$Y+$7j!#eb$7mO2Q35O2Q36O2Q37O2Q!$X0}3=Q7mO2S7nQ3?O2S7oQ3AO2S7pQ3CO2S7qQ3EO2S7r!#L\@7!%/0+g!s3$!vtO3GO2Q3HO2Q!$UuN!#7Y>!u\3O!u\&sQ3QO2S7tQ3SO2S7uQ3!}V$vQ3!}V$w!}f&xQ3ZO2S7yQ3\O2S7zQ3^O2S7{!#80%|!s-&}O1S7~!$PB/7|O1S80!s:1{O1S81!s:1zO1S82!s:1yO1S83!s:1xO1S84!s:1wO1S85!s:1vO1S86!s:1uO1S87!s:1tO1S88!s:1sO1S89!s:,!$S6%uQ89Q3t!v^'O6Q88Q3tQ!vf&O6Q87!s6$t!$Q=&86!s6$u!$Q=&85!s6$v!$Q=&84!s6$w!#Is&83!s6$x!$Q=&82!s6$y!$Q=&81!s6$z!$Q=&80Q3vQ!wN&O6Q7~Q3wQ!wV&!#:<+}!#:<$8:!#:<%}!#:<O8:!#c@9S8;eQ8;!#Is07w!{a/wO!#eb{{!wK$Q3|O2Q3}O2Q3~O2Q40!#Is&42O2Q43O2Q!$Ncj7r!#:V$8<!$Ex$8=!$Ex$8>!$Ex$8?!{n%8@!s-&AO1S8!$M%08@O1S8!$M%08?O1S8!$M%08>O1S8!$M%08=O1S8!$M%08<O1S8!$M%07rO1S8!$M%07qO1S8!$M%07pO1S8!$M%/Q7oO1S8K!s:1nO1S8L!$G+,!t>$4KQ8L!{v$=!{v+K!z^$n!$LW&8J!s6$o!$LW&8!#G4$p!$LW&8!#G4$q!$LW&8MQ8!#G7$r!#Gg&8FQ3tQ!w9&O6Q8E!s6$=!$H#&8D!s6$>!$H#&8CQ3vQ!wQ&O6Q8BQ3wQ!wY&!{y+8A!{y&N!{y%!s6&!{yLN!#7-9S8OeQ8Oe!y]C!y5$P!y]&Q!y]&R!y]&!$LO%8T!s-&UO1S8!$LC08TO1S8!$LC08SO1S8!$LC08RO1S8!$LC08QO1S8Z!s:1PO1S8[!s:,!yU%8MQ8[!wV'!vn&Z!w6$P!wV+Y!s6$Q!wV+X!s6$R!wV+W!wV$!$LG'8V!wV$T!wV2U!wV&\!wV&U!wVQ\!wV<]eQ8]!#ebP!$LL=!#~h$7j!w`&^!#~h~!#~h68^O2S8_!#~h$8`!#~h$8a!#~h$8b!#~h$8c!#@+@8c!#7I,8cO!#~h~!#~hW!u\%d!#~h$8e!#~h$8f!#~h$8g!#Fd$8!%Po$S8i!#~h$8j!#~h$8k!#~h$8l!wk&m!s-&nO1S8o!#|d/8mO1S8p!s:1lO1S8q!s:1kO1S8r!s:1jO1S8s!s:1iO1S8t!s:1hO1S8u!s:1gO1S8v!s:1fO1S8w!s:1eO1S8x!s:1dO1S8y!#~h58yQ!#~h$8!#>\%x!}A$d!#~h&8w!s6$e!#~h&8v!s6$f!#~h&8u!s6$g!#~h&8t!s6$h!#@+'s!s6$i!#~h&8r!s6$j!#~h&8q!s6$k!#~h&8p!~Y$l!~Y+o!~Y$m!~Y2n!~Y&z!~Y&n!~YQz!#K/9S8{eQ8{!#@+08h!{a/h!#@+|O!wK$!#~h~!#~h28c!#@+%|!#x1$8}!#x1$8~!#x1$90!{n%9!%=:$S92O1S93!#w9/91O1S94!s:10O1S95!s:08~O1S96!s:1}O1S97!s:1|O1S98!s:1cO1S99!s:1bO1S9:!s:1aO1S9;!s:1`O1S9<!s:1_O1S9=!s:,!#~h'9=Q!#~h$!{v&9<!z^$_!#~h&9;!s6$`!#~h&9:!s6$a!#~h&99!s6$b!#~h&9>Q98!s9$c!#@+&97!s6$|!#z8&96!s6$}!#z8&95!s6$~!#z8&94Q3vQ!wQ&O6Q93Q3wQ!wY&!{y+9!xu%S9?!{y%!s6&!{yK9?!#z8:9@eQ9@e!y]C!y5$A!y]%9B!y]%9C!y]&D!sF&E!s-&FO1S9!$Mz09EO1S9!$Mz09DO1S9!$Mz09CO1S9!$-'09BO1S9!$-'09AO1S9!$-',!yU%9>Q9L!wV'!vn&KQ3tQ!u2&O6Q9J!s6$B!wV+I!s6$C!wV+H!wV$D!sf+G!wV$E!wV2F!wV&!$j5%!s6&!wVLM!wV<NeQ9N!#`mc!$En~!$En/!$E4'7g!xl&O!#\w&5lO2Q5mO2Q5nO2!#{@$9P!#\w/9PO1S9Q!#\w=9P!#7E&9Q!#?{N5rO2Q5sO2Q!$C[r9O!#\w$9R!#Cq~!#Cq69RO2S9S!#Cq$9T!#Cq$9U!#Cq$9V!#Cq$9W!#Cq@9W!#;6,9WO!#Cq~!#CqW!u\%X!#Cq$9Y!#Cq$9Z!#Cq$9[!#Cq$9\!#Cq$9]!#Cq$9^!#Cq$9_!#Cq$9!%1N%9a!s-&bO1S9c!#Am/9aO1S9d!s:1`O1S9e!s:1_O1S9f!s:1^O1S9g!s:1]O1S9h!s:1\O1S9i!s:1[O1S9j!s:1ZO1S9k!s:1YO1S9l!s:1XO1S9m!#Cq59mQ!#Cq$9R!#4f$lQ3tQ!vf&O6Q9k!s6$Y!#Cq&9j!s6$Z!#Cq&9i!s6$[!#Cq&9h!s6$\!#Cq&9g!s6$]!#Cq&9f!s6$^!#Cq&9e!s6$_!#Cq&9dQ3vQ9!%-t'9cQ3wQ!wV&!#6F+b!#6F%n!#6F%b!#6FPn!#Cq:9oeQ9o!#Cq09\!{a/\O!#Cq}!~{$!#Cq~!#Cq19W!#Cq$9p!#=:%q!#=:%r!#=:%!$vB%9t!s-&uO1S9v!#<B0tO1S9w!s:1sO1S9x!s:1rO1S9y!s:1qO1S9z!s:1pO1S9{!s:1WO1S9|!s:1VO1S9}!s:1UO1S9~!s:1TO1S:0!s:1SO1S:1!s:,!#Cq':1Q!#Cq$!{v&:0!z^$S!#Cq'~!s6$T!#Cq'}!s6$U!#Cq'|!s6$V!#Cq&:2Q9{!s9$W!#Cq'z!s6$p!#?A'y!s6$q!#?A'x!s6$r!#?A'w!{y$s!{y+v!{y$t!{y2u!{y%:3!{y&u!{yP:3!#?A::4eQ:4e!y]C2O2S:5!y]%:6!y]%:7!y]%:!%3;%:!%3;%::O1S:!#H`0:9O1S:!#H`0:8O1S:=!s:17O1S:>!s:16O1S:?!s:15O1S:@!s:,!yU%:2Q:@!wV'!v^%:?Q3tQ!u2&O6Q:>!s6$6!wV':=!s6$7!wV':<Q3vQ:!%/$':;Q3wQ:!%/$1:!%/$%:A!wV%:!%/$P:A!wV<BeQ:B!$C[q9O!w`&CO!$C[~!$C[5:CO2S:D!$C[$:E!$C[$:F!$C[$:G!$C[$:H!#@+@:H!#7I,:H!#@+P6lO2Q6mO2Q!$B~|!u\%I!$B~$:J!$B~$:K!$B~$:L!#Fd$:M!#@+$:N!$B~$:O!$B~$:P!$B~$:Q!wk&!%4/%:SO1S:T!$?h/:RO1S:U!s:1QO1S:V!s:1PO1S:W!s:1OO1S:X!s:1NO1S:Y!s:1MO1S:Z!s:1LO1S:[!s:1KO1S:\!s:1JO1S:]!s:1IO1S:^!s:,!$B\$7;Q:^Q!$@r$:!#lU$:]!}A$I!$@r&:\!s6$J!$@r&:[!s6$K!$@r&:Z!s6$L!$@r&:Y!s6$M!#@+&:X!s6$N!$@r&:W!s6$O!$@r&:V!s6$P!$@r&:U!~Y$Q!~Y+T!~Y$R!~Y2S!~Y&_!~Y&S!~YQ_!#K/9S:`eQ:`!#@+0:M!{a/MO!$@r}!~{%!$@r~!$@r0:H!#@+$:a!$8/$:b!$8/$:c!$8/$:d!{n&e!s-&fO1S:g!$77/:eO1S:h!s:1dO1S:i!s:1cO1S:j!s:1bO1S:k!s:1aO1S:l!s:1HO1S:m!s:1GO1S:n!s:1FO1S:o!s:1EO1S:p!s:1DO1S:q!$9;,PQ7EQ7TQ:qQ!$>f$!{v'p!z^$D!$>f&:o!s6$E!$>f&:n!s6$F!$>f&:m!s6$G!$>f&:rQ:l!s9$H!#@+&:k!s6$a!$:6&:j!s6$b!$:6&:i!s6$c!$:6&:h!{y$d!{y+g!{y$e!{y2f!{y&s!{y&f!{yQs!#7-9S:teQ:te!y]C!y5$u!y]&v!y]&w!y]&!$RM%:y!s-&zO1S:{!wY1yO1S:|!s:1xO1S:}!s:1wO1S:~!s:1vO1S;0!s:1uO1S;1!s:,!yU%:rQ;1!wV'!v^%;0!s6$u!wV+~!s6$v!wV+}!s6$w!wV+|!wV$!$N5':{!wV$y!wV2z!wV%;2!wV&z!wVP;!#;^:S;3eQ;3!$>f{!sj7Q!%~aW!#5@=!%}|02!#AQ%;4!|1$Q2QO2Q!%|Y%2SO2Q2TO2Q2UO2Q2VO2S;5!#]B/;5O1S;6!#]B=;5!#7h&;6!#@FN2YO2Q2ZO2Q!%{$,!#6j7!%z{k!vS>!%z>9!vX$7!#7n$;8!$BEC;9!v[19O1S;:!v[?9!v[+:!v[P!$BE6!$B@~!$B@+!vc>!$B=&;8!$B=$;;!$B=>;<!vK1<O1S;=!vK?<!vK+=!vKP!#=q6!$B8b;;!#d?$;>O!$B8q!w#=3=Q;>O2S;?!$B5$;!%XH$S;A!$B5$;B!$B5$;C!#K6@;C!#BS,;CO!$B5d!$B0L!uT>O!uT&D!$B,$;E!$B,$;F!$B,$;G!$B,$;H!#K-$;I!$B,$;J!$B,$;K!$B,$;L!}n&MO1S;N!$?y/;LO1S;O!s:1KO1S;P!s:1JO1S;Q!s:1IO1S;R!s:1HO1S;S!s:1GO1S;T!s:1FO1S;U!s:1EO1S;V!s:1DO1S;W!$Ai5;WQ!$Ai$;>!#<G$VQ3tQ!vJ&O6Q;U!s6$E!$Ai&;T!s6$F!$Ai&;S!s6$G!$Ai&;R!s6$H!#Jj&;Q!s6$I!$Ai&;P!s6$J!$Ai&;O!s6$K!$Ai&;NQ3wQ!w2&!#=/';M!#=/%X!#=/$!s6&!#=/KX!#a>9S;YeQ;Y!#JZ0;!#S=-;!#S=-!}&o{!w8$!$AVQ!$AQL!t9-;C!#9_%Z!$:o$;[!$:o$;\!$:o$;]!{?&^O1S;_!$9o/;]O1S;`!s:1\O1S;a!s:1[O1S;b!s:1ZO1S;c!s:1CO1S;d!s:1BO1S;e!s:1AO1S;f!s:1@O1S;g!s:1?O1S;hQ!$A24;!%sI$=!{?+g!z#$?!$A2&;f!s6$!%fc';e!s6$A!$A2&;d!s6$B!$A2&;iQ;c!s9$C!#J3&;b!s6$Z!$<Z&;a!s6$[!$<Z&;`!s6$\!$<Z&;_!{B$]!{B2^!{B&j!{B&^!{BQj!#5x9S;keQ;ke!y-@!xf$l!y-&m!y-&n!y-&o!sF&pO1S;q!w>1oO1S;r!s:1nO1S;s!s:1mO1S;t!s:1lO1S;u!s:,!x~%;iQ;u!w#'!#I\%t!s6$l!w#+s!s6$m!w#+r!s6$n!w#+q!w#$o!w#2p!w#&v!w#&p!w#Qv!w#<weQ;w!$@Kq;;!w<&x!#{XrA!s%<33Q;xO2S;y!#{U$;z!#{U$;{!#{U$;|!#{U$;}!#>?A}!#68-}O!#{Ud!#{PL!uT=2r!uT&~!#{M$<0!#{M$<1!#{M$<!#Dg%<3!#>?$<4!#{M$<5!#{M$<6!#{M$<7!w`%<8O1S<!%?R0<7O1S<!%?R0<6O1S<!%?R0<5O1S<!%?R0<4O1S<!%?R0<3O1S<!%?R0<2O1S<!%?R0<1O1S<!%?R0<0O1S<A!s:0;~O1S<B!#{15<BQ!#{1$;!#zI$<A!|b$~!#{1&<@Q3tQ!vR&O6Q<?!s6$1!#{1&<>!s6$2!#{1&<=!s6$3!#>?&<<!s6$4!#{1&<;!s6$5!#{1&<:!s6$6!#{1&<9Q3wQ!w2&!}z+<8!}z%<C!}z%!s6&!}zK<C!#Hc9S<DeQ<D!#>?0<3!{,-<3!#>?yO!w8$!#zvQ!#zqL!t9-;}!#>?$<E!#t7$<F!#t7$<G!#t7$<!#[Q%<IO1S<!$8>0<HO1S<!$8>0<GO1S<!%?C0<FO1S<!%?C0<EO1S<!%?C0;}O1S<!%?C0;|O1S<!%?C0;{O1S<!%?C0;zO1S<!%?C0;yO1S<!%?C,!#zR'<SQ!#zR$!{?'!#Ep$y!#zR&<!#Ep$z!#zR&<!#Ep${!#zR&<!#Ep$|!#zR&<TQ<N!s9$}!#>?&<M!zz$E!#uz&<L!s6$F!#uz&<K!s6$G!#uz&<J!{B$!%>w1<!%>w%<U!{B&!%>wP<U!#5x9S<VeQ<Ve!y-@!xf$W!y-&X!y-&Y!y-&Z!sF&[O1S<\!xJ1ZO1S<]!s:1YO1S<!%?<0<XO1S<!%?<0<WO1S<!%?<,!x~%<TQ<`!w#'!v?%<_!v_$W!w#+^!s6$X!w#+]!s6$Y!w#+\!w#$Z!w#2[!w#&a!w#&[!w#Qa!w#<beQ<b!$>^~!$>^S!#3w<!$>[';!$#^%<c!$>[><d!#Y=/<dO1S<e!#Y==<d!#64&<e!#>6N!$>[7!$>Vb<c!#Y=$<f!#A|~!#A|3<fO2S<!&#6%<!&#6%<!&#6%<!&#6%<!%B&A<!%B&-<!%B&Q!#A|~!uT%l!#A|%m!#A|%n!#A|%o!#A|%p!#A|%q!#A|%r!#A|%s!#A|%!$5K%<uO1S<!$YZ0<tO1S<!$YZ0<sO1S<!$YZ0<rO1S<y!s:1qO1S<z!s:1pO1S<{!s:1oO1S<!&#;0<nO1S<!&#;0<mO1S<!&#;0<lO1S=0!#A|5=0Q!#A|$<!%3q$<~Q3tQ!vJ&O6Q<}!s6$m!#A|'|!s6$n!#A|'{!s6$o!#A|'z!s6$p!#A|'y!s6$q!#A|'x!s6$r!#A|'w!s6$s!#A|'vQ3wQ<!$4|1<!$4|%=1!#5_%!$4|P=1!#A|:=2eQ=2!#A|1p!{,/pO!#A|z!~A$!#A|~!#A|%<!%>Z%=3!#;t$=4!#;t$=5!#;t$=6!{?%=7O1S=!$YK0=6O1S=!$YK0=5O1S=!$YK0=4O1S=!$7i0=3O1S=!$7i0<kO1S=!$7i0<jO1S=!$7i0<iO1S=!$7i0<hO1S=@!s:1gO1S=AQ!#A|4=!&@#$3!{?'=!#J,$!%y>'=!#J,$!%y>'=!#J,$!%y>'=!#J,$!%y>'=BQ=!#J0$!%<2'=;Q3tQ!vu&O6Q=:!s6$4!#={&=9!s6$5!#={&=8Q3wQ!w5&!{B+=7!{B&!#J@%!s6&!{BLC!#={:=DeQ=De!y-@!xf$!#H+%=!#H+%=!#H+%=!#H+%=IO1S=!#H+0=HO1S=!#H+0=GO1S=!#H+0=FO1S=!#H+0=EO1S=!#H+,!x~%=BQ=N!w#'!v?%=M!v_$!#E}'=L!s6$!#E}'=K!s6$!#E}'=J!w#$!#E}1=!#E}%=O!w#&!#E}P=O!w#<PeQ=P!$<iq<!$^f%=QO!$<iqA!s%<4aQ=QO2S=R!$<f$=S!$<f$=T!$<f$=U!$<f$=V!#>?@=V!#68,=VO!$<fd!$<aL!uT=5j!uT&W!$<^$=X!$<^$=Y!$<^$=Z!#Dg$=[!#>?$=\!$<^$=]!$<^$=^!$<^$=!&`<%=`O1S=a!$:R/=_O1S=b!s:1^O1S=c!s:1]O1S=d!s:1\O1S=e!s:1[O1S=f!s:1ZO1S=g!s:1YO1S=h!s:1XO1S=i!s:1WO1S=j!$<B5=jQ!$<B$=!#pF$=i!|b$W!$<B&=h!s6$X!$<B&=g!s6$Y!$<B&=f!s6$Z!$<B&=e!s6$[!#>?&=d!s6$\!$<B&=c!s6$]!$<B&=b!s6$^!$<B&=a!}z$_!}z2`!}z&k!}z&`!}zQk!#Hc9S=leQ=l!#>?0=[!{,/[!#>?x2r!w8$!$</Q!$<&L!t9-=V!#>?%m!$5H$=n!$5H$=o!$5H$=p!{?&qO1S=r!$4H/=pO1S=s!s:1oO1S=t!s:1nO1S=u!s:1mO1S=v!s:1VO1S=w!s:1UO1S=x!s:1TO1S=y!s:1SO1S=z!s:1RO1S=!$7D,!$;c'={Q!$;c$!{?'z!z#$R!$;c&=y!s6$S!$;c&=x!s6$T!$;c&=w!s6$U!$;c&=|Q=v!s9$V!#>?'u!s6$m!$73&=t!s6$n!$73&=s!s6$o!$73&=r!{B$p!{B2q!{B&}!{B&q!{BQ}!#5x9S=~eQ=~e!y-@2O2S>0!y-%>1!y-%>!#7%$S>3!sF&4O1S>5!w>0>3O1S>6!s:12O1S>7!s:11O1S>8!s:10O1S>9!s:,!x~%=|Q>9!w#'!v?%>8Q3tQ!tn&O6Q>7!s6$1!w#'>6!s6$2!w#'>5Q3wQ!u-&!w#+>4!w#%>!%?N%!s6&!w#K>:!w#;>;eQ>;!%Rd~!%Rda!#4,=!%Ra4!xY$<!#31$>=!$7BC>>!#Y^/>>O1S>?!#Y^=>>!#6U&>?!#>WN!$7B~!$7Bd>=!$7B$>@!$7B>>A!vK1AO1S>B!vK?A!vK+B!vKP!$7Bv>@!#]'$>CO!$7B~!$7B2>CO2S>D!$7B$>E!$7B$>F!$7B$>G!$7B$>!$[RA>!$/;->!$[RQ!$7B~!uT%I!$7B$>J!$7B$>K!$7B$>L!$7B$>!$[J%>N!$7B$>O!$7B$>P!$7B$>!$[J%>RO1S>!$660>QO1S>!$660>PO1S>!$660>OO1S>!$660>NO1S>W!s:1MO1S>X!s:1LO1S>Y!s:1KO1S>Z!s:1JO1S>[!s:1IO1S>\!$7B5>\Q!$7B$>!$-Q$>[Q3tQ!vJ&O6Q>Z!s6$J!$7B&>Y!s6$K!$7B&>X!s6$L!$7B&>W!s6$!$[-'>V!s6$N!$7B&>U!s6$O!$7B&>T!s6$P!$7B&>SQ3wQ>Q!#9M1R!#9M%]!#9M%R!#9MP]!#Zi9S>^eQ>^!#Ej0>!$Zv->!$Zv_!zT>{!w8$!$7B~!$7B&>!$Zk%>_!$1:$>`!$1:$>a!$1:$>!&JE%>cO1S>!$660>bO1S>!$660>aO1S>!$660>`O1S>!$660>_O1S>h!s:1HO1S>i!s:1GO1S>j!s:1FO1S>k!s:1EO1S>l!s:1DO1S>mQ!$7B4>!'+]$=!{?+l!z#$D!$7B&>k!s6$E!$7B&>j!s6$F!$7B&>i!s6$G!$7B&>nQ>h!s9$!$ZO'>g!s6$_!$3A&>f!s6$`!$3A&>e!s6$a!$3A&>d!{B$b!{B2c!{B&o!{B&c!{BQo!#5x9S>peQ>pe!y-@!xf$q!y-&r!y-&s!y-&!#kL%>uO1S>v!w>1tO1S>w!s:1sO1S>x!s:1rO1S>y!s:1qO1S>z!s:,!x~%>nQ>z!w#'!#Ej%y!s6$q!w#+x!s6$r!w#+w!s6$s!w#+v!w#$!#iH1>!#iH%>{!w#&!#iHP>{!w#<|eQ>|!$7Bq>!%\$%>}!#tD~!#tD3>}O2S>~!#tD$?0!#tD$?1!#tD$?!#?b$S?3!#>?@?!$/;-?3O!#tD~!#tDO!uT$?4!#tD$?5!#tD$?6!#tD$?7!#Dg$?8!#>?$?9!#tD$?:!#tD$?;!#tD$?<!w`%?=O1S?!$660?<O1S?!$660?;O1S?!$660?:O1S?!$660?9O1S?B!s:18O1S?C!s:17O1S?D!s:16O1S?E!s:15O1S?F!s:14O1S?G!#tD5?GQ!#tD$>!#rt$?FQ3tQ!vJ&O6Q?E!s6$5!#tD&?D!s6$6!#tD&?C!s6$7!#tD&?B!s6$8!#>?&?A!s6$9!#tD&?@!s6$:!#tD&??!s6$;!#tD&?>Q3wQ!w2&!}z+?=!}z%?H!}z%!s6&!}zK?H!#Hc9S?IeQ?I!#>?0?8!{,/8!#>?yO!w8$!#tD~!#tD&?3!#>?$?J!#n<$?K!#n<$?L!#n<$?M!{?&NO1S?!$660?MO1S?!$660?LO1S?!$660?KO1S?!$660?JO1S?!&NS0?3O1S?T!s:12O1S?U!s:11O1S?V!s:10O1S?W!s:0>~O1S?XQ!#tD4?XQ!#tD$!{?'!#Ep$~!#tD&?V!z7$0!#tD&?U!s6$1!#tD&?T!s6$!#N5%6S?YQ?S!s9$3!#>?&?R!s6$J!#pC&?Q!s6$K!#pC&?P!s6$L!#pC&?O!{B$M!{B2N!{B&Z!{B&N!{BQZ!#pC:?[eQ?[e!y-@!xf$\!y-&]!y-&^!y-&!#kL%?`O1S?!&NL0?_O1S?!&NL0?^O1S?c!s:1]O1S?d!s:1\O1S?e!s:,!x~%?YQ?e!w#'!v?%?d!s6$\!w#+c!s6$]!w#+b!s6$^!w#+a!w#$!#iH1?!#iH%?f!w#&!#iHP?f!w#<geQ?g!$7B~!$7Bv>!'z+$S?h!$7B>?!'fE0?iO1S?!'fE>?!'fE'?!'fEO!$7Bw?h!#Y=$?k!#A|~!#A|3?kO2S?l!#A|%m!#A|%n!#A|%o!#A|%p!#A|A!$/;-?!$/;-!#A|~!#A|E!uT%q!#A|%r!#A|%s!#A|%t!#A|%u!#A|%v!#A|%w!#A|%x!#A|%!$~&%?zO1S?!$660?yO1S?!$660?xO1S?!$660?wO1S?!$660?vO1S@!'6K0?uO1S@!'6K0?tO1S@!'6K0?sO1S@!'6K0?rO1S@!'6K0?qO1S@5!#A|5@5Q!#A|$?kO2O6Q@4Q3tQ!vJ&O6Q@3!s6$r!#A|&@2!s6$s!#A|&@1!s6$t!#A|&@0!s6$u!#A|'~!s6$v!#A|'}!s6$w!#A|'|!s6$x!#A|'{Q3wQ?!%#b1?!%#b%@6!#5_%!%#bP@6!#A|:@7eQ@7!#A|1u!{,/uO!#A|z!~A$!#A|~!#A|&p!#A|$@8!#;t$@9!#;t$@:!#;t$@!$_;%@<O1S@!$660@;O1S@!$660@:O1S@!$660@9O1S@!$660@8O1S@A!#<00pO1S@B!s:1oO1S@C!s:1nO1S@D!s:1mO1S@E!s:1lO1S@!'5P,!#A|'@!'Q>$3!{?+!#J,$l!#A|&@!#J,$m!#A|&@!#J,$n!#A|&@!#J,$o!#A|&@GQ@!#J0$p!#A|&@@Q3tQ!vu&O6Q@?!s6$9!#={&@>!s6$:!#={&@=Q3wQ!w5&!{B+@<!{B&!#J@%!s6&!{BLH!#={:@IeQ@Ie!y-@!xf$!#H+%@!#H+%@!#H+%@!#H+%@NO1S@!#H+0@MO1S@!#H+0@LO1S@!#H+0@KO1S@!#H+0@JO1S@!#H+,!x~%@GQ@S!w#'!v?%@R!v_$!#E}'@Q!s6$!#E}'@P!s6$!#E}'@O!w#$!#E}1@!#E}%@T!w#&!#E}P@T!w#<UeQ@U!$7Bq?h!w<&VO!$7B~!$7B2@VO2S@W!$7B$@X!$7B$@Y!$7B$@Z!$7B$@[!#>?@@!$/;-@[O!$7B~!$7BO!uT%\!$7B$@]!$7B$@^!$7B$@_!#Dg$@`!#>?$@a!$7B$@b!$7B$@c!$7B$@!%D&%@eO1S@!$660@dO1S@!$660@cO1S@!$660@bO1S@!$660@aO1S@j!s:1`O1S@k!s:1_O1S@l!s:1^O1S@m!s:1]O1S@n!s:1\O1S@o!$7B5@oQ!$7B$@V!|R%n!|b$\!$7B&@m!s6$]!$7B&@l!s6$^!$7B&@k!s6$_!$7B&@j!s6$`!#>?&@i!s6$a!$7B&@h!s6$b!$7B&@g!s6$c!$7B&@f!}z$d!}z2e!}z&p!}z&e!}zQp!#Hc9S@qeQ@q!#>?0@`!{,/`O!$7Bz!~A%!$7B~!$7B$@[!#>?%r!$1:$@s!$1:$@t!$1:$@!+Ut$S@vO1S@!$660@uO1S@!$660@tO1S@!$660@sO1S@!$660@rO1S@!%FT0@[O1S@!%FT0@ZO1S@!%FT0@YO1S@!%FT0@XO1SA!%FT0@WO1SA!%FT,!$7B'A!'S#$a!{?'A0!z#$W!$7B&@~!s6$X!$7B&@}!s6$Y!$7B&@|!s6$Z!$7B&A2Q@{!s9$[!#>?'z!s6$r!$3A&@y!s6$s!$3A&@x!s6$t!$3A&@w!{B$u!{B2v!{B%A3!{B&v!{BPA3!#5x9SA4eQA4e!y-@2O2SA5!y-%A6!y-%A7!y-%A!$d:%A9O1SA:!w>0A8O1SA;!s:17O1SA<!s:16O1SA=!s:15O1SA>!s:,!x~%A2QA>!w#'!v?%A=Q3tQ!tn&O6QA<!s6$6!w#'A;!s6$7!w#'A:Q3wQA8!w#1A9!w#&!&,i%!s6&!w#L?!w#<@eQA@!%K@~!%K@3!#??;1!#??$=!#4SU!+S3B!+]`020Q!+Qc$2O2Q2!s'$!+[0$24O2Q25O2Q26O2Q27O2SA!$4B0AAO1SA!$4B>A!$4B'A!$4BP:O2SA!%/C$QAC!sF-!+O/A4!#Z:&S!vXV!%]U?1AQ1Bf5!'L1%5O!'~V:AD!v{-P!tz&!+Ff0X!+Pm$!+G@9AE!sX5Z!sX%!+A09AF!tW%]Q1^!sO%_O2SA!+7$&a!s=+!'+v'AH!sB4!'M+'AI!sB4!'M+'AJO2SAK!xt1KO1SAL!xt?K!xt+L!xtO!'/S$!uG,MO!#<#&!xo=5!xo'!+d/%!&3Dr!+[~-2!&'k%AN!$A1%!+Z-$2AO2Q2BO2Q2CO2Q2DO2SAO!vR1OO1SAP!vR?O!vR+P!|HPG!vCF6!#cH2!&6iy!#fj'A!+<>%AQ!#fj>AR!vC1RO1SAS!vC?R!vC+S!#fjS!vCC!#feMAQ!#fe$ATO!&6Y~!&6Y+33QATO2SAU!#fb$AV!#fb$AW!#fb$AX!#fb$AY!vT%!#OI:AY!#GB,AYO!#fbT!vdC!&6IN2r!uL&Z!#fZ$A[!#fZ$A\!#fZ$A]!#fZ$A^!#OA$A_!#fZ$A!&63%A!}F'bO1SA!&630AaO1SA!&630A`O1SA!&630A_O1SA!&630A^O1SA!&630A]O1SA!&630A\O1SA!&630A[O1SA!&630AZO1SAk!#f>5AkQ!#f>$AT!#A8$jQ3tQ!v-&O6QAi!s6$[!#f>&Ah!s6$\!#f>&Ag!s6$]!#f>&Af!s6$^!#N}&Ae!s6$_!#f>&AdQ3vQA!&5C'AcQ3wQA!&5C1A!&5C%Al!#BP%!&5CPAl!#f-:AmeQAm!#Nm0A^!zQ/^O!#Nm]!|K;O!v}$!#f'A!{?C!&53?AY!#Nb$An!#_s$A!%J>%A!#`3%AqO1SAr!#_//ApO1SAs!s:1oO1SAt!s:1nO1SAu!s:1YO1SA!&5m0AXO1SA!&5m0AWO1SA!&5m0AVO1SA!&5m0AUO1SAz!#e_5AzQ!#e_$!z`'y!yh$U!#e_&Ax!s6$V!#e_&Aw!s6$W!#e_&Av!s6$X!#e_&A{QAu!s9$Y!#NF&At!s6$n!#a^&As!zc$!%Kq'Ar!zc$!$^R1A!$^R%A|!zc&!$^RPA|!#aN:A}eQA}e!xW=!x?$~!xW%B!&WA%B!%i0%B2O1SB!&WA0B1O1SB!&WA0B0O1SB!&WA0A~O1SB!&WA,!xO%A{QB6!vP'!ux%B5!s6$~!vP'B4Q3vQB!&TJ'B3Q3wQB!&TJ1B!{A%SB7!vP%!s6&!vPKB7!vP;B8eQB8!#dxqA!$Qn%B9O!&3#~!&3#+4aQB9O2SB:!#du$B;!#du$B<!#du$B=!#du$B>!#<R@B>!#5#,B>O!#duT!#49B!&2oN5j!uL&?!#dm$B@!#dm$BA!#dm$BB!#Bj$BC!#<R$BD!#dm$B!&Xs%B!+@&%BGO1SBH!#bu/BFO1SBI!s:1EO1SBJ!s:1DO1SBK!s:1CO1SBL!s:1BO1SBM!s:1AO1SBN!s:1@O1SBO!s:1?O1SBP!#dQ5B!'^4$!u~%O6QBOQ3tQ!v-&O6QBN!s6$@!#dQ&BM!s6$A!#dQ&BL!s6$B!#dQ&BK!s6$C!#<R&BJ!s6$D!#dQ&BI!}C$!&Z#'BH!}C$F!}C2G!}C&Q!}C&G!}CQQ!#dA:BReQBR!#<R0B!%n<-BC!#<Ru2r!v}$!#d>A!{?C!&1Y?B>!#<R$BS!#^-$B!&y[%BU!s-&VO1SBW!#]B/BUO1SBX!s:1TO1SBY!s:1SO1SBZ!s:1>O1SB[!s:1=O1SB\!s:1<O1SB]!s:1;O1SB!'D$0B:O1SB_!#cr5B_Q!#cr$!z`'^!yh$:!#cr&B]!s6$;!#cr&B\!s6$<!#cr&B[!s6$=!#cr&B`QBZ!s9$>!#<R&BY!s6$S!#_q&BX!zc$!&zj'BW!zc$U!zc2V!zc&!%J<%!s6&!zcLa!#_a:BbeQBbe!xW=!x?$c!xW&!#qp%B!&6t%BfO1SB!&6t0BeO1SB!&6t0BdO1SB!&6t0BcO1SB!&6t,!xO%B`QBj!vP'!v0&i!s6$c!vP+h!vP$!#o@'Bg!vP$!&3}1B!&3}%B!%#l%B!&3}PBk!vP<leQBl!$=Jh!#bK%!#\S%!#Y$sN!#U[,!wv$m!$o^'!&-|5Bn!#U[/BnO1SBo!#U[=Bn!#4{&Bo!#XxOY!#40E7!#U[F!#@/$Bm!#U[$Bp!#@/~!#@/1pO2SBq!#@/%r!#@/%s!#@/%t!#@/%u!#@/A!$58-B!$58-!#@/~!#@/>!uL$v!#@/%w!#@/%x!#@/%y!#@/%!+|3$SB{!#@/%!'BY%B!%ZH%B~O1SC!'fP0B}O1SC!'fP0B|O1SC!'fP0B{O1SC!'fP0BzO1SC!'fP0ByO1SC!'fP0BxO1SC!'fP0BwO1SC!'fP0BvO1SC8!#@/5C8!#@/&pO2O6QC7Q3tQ!v-&O6QC6!s6$w!#@/&C5!s6$x!#@/&C4!s6$y!#@/&C3!s6$!,#[%6QC2!s6${!#@/&C1Q3vQB!'Aa'C0Q3wQB}!#4x1~!#4x$C9!#4x%~!#4xOC9!#@/:C:eQC:!#@/1!+18-B!+18-!#@/np!#@/~AQBu!#@/$C;!#:V$C!$__%C!$L#%C>O1SC?!#:-/C=O1SC@!s:1<O1SCA!s:1;O1SCB!#:j0uO1SCC!s:1tO1SCD!s:1sO1SCE!s:1rO1SC!'eF0BqO1SCG!#@/5CG!#@/&!z`&F!yh$q!#@/&CE!s6$r!#@/&CD!s6$s!#@/&CC!s6$t!#@/&CHQCB!s9$u!#@/&CAQ3tQ!vY&O6QC@Q3vQC!$_6'C?Q3wQ!vi&!zc+C>!zc&I!zc%!s6&!zcLI!#<]:CJeQCJe!xW=!x?$K!xW&!&4m%C!$;y%CNO1SC!'g?0CMO1SC!'g?0CLO1SC!'g?0CKO1SC!'g?,!xO%CHQCR!vP'!v0&Q!vP$K!vP+P!vP$!&2='CO!vP$!$;U1C!$;U%CS!vP&!$;UPCS!vP<TeQCTe!#{<V!#<R7>!#<R&!vp$UO!#pv7!#<Rs2`QCUO2SCVQ2eO2SCWQ2fO2SCXQ2gO2SCY!%4I$CZ!#<R@CZ!#5#,CZ!#<RP!,=i$!#49A8!#k/NN!uL&[Q2SO2SC\Q2TO2SC]Q2!s>$^!#Bj$C_!#<R$C`Q2YO2SC!#k#%C!$|Y%CcO1SCd!t?$y!'r2'!tX$!'r2%C!|A-CbO1SCfQ!s:0aO1SCg!s:1`O1SCh!s:1_O1SCi!s:1^O1SCj!s:1]O1SCk!s:1\O1SCl!s:1[O1SCm!s:02!}]$n!s:1!}]$o!s:1!}]$p!s:1!}]$q!s:/f7O1!s6$r!s6,O2QCqQ3sf7Q2!'qR$CpQ3tQ!,Nn%O6QCo!s6$L!'qb&Cn!s6$M!'qb&CrQC!&{x$!x2%O6QCl!~W$!x:%O6QCk!s6$!xB%O6QCj!s6$!xJ%O6QCi!s6$!xR%O6QCh!s6$_!#>^'g!s6$!xb%O6QCfQ3vQC!#m''CdQ3wQC!$~>1C!$~>%C!&YW%C!$~>PCs!#HK9SCteQCt!#>^0C_!|]/_!#>^u5j!v}$!#zF6!#>^$!#y:O!}K8CZ!#>^%u!~@$SCv!|d&!+/+%CxO1SC!uA%!|l,9!|l/z!{8-wO1SC{Q!s:0vO1SC|!s:1uO1SC}!s:1ZO1SC~!s:1YO1SD0!s:1XO1SD1!s:1WO1SD2!s:1VO1SD3!s:02`O1SD4!s:1_O1SD5!s:1^O1SD6!s:1]O1SD7!s:/f8O!tV%r!s6,O2QD7Q3sf8Q2!%6U$D!+k,$]!|l'D!$]v$^!|l'D4!s6$_!|l'D8QD3!s9$`!|l'D2!{t$!#8N$O6QD1!s6$!#8V$O6QD0!s6$!#8^$O6QC~!s6$!#8f$O6SD9QC}!s9$Z!#@j'|!s6$!xe%O6QC{!|o$v!|o+y!|o$w!|o2x!|o%D!%Jr%!s6&!|oKD:!#9&9SD;eQD;e!zc=2O2SD<!zc%D!#F;%D!#Z3%D?O1SD@!wu0D>O1SDA!s:1=O1SDB!s:1<O1SDC!s:,!zA%D9QDC!vP'!ux%DBQ3tQ!tR&O6QDAQ3vQD!#D+'D@Q3wQD>!vP1D?!vP&D!vP%!s6&!vPLD!vP<EeQDE!%ND~!$4'~!$4'$7f!x/&F!$4'CDG!#Z1/DGO1SDH!#Z1=DG!#7E&DH!#@wO!$4'~!$4'[DF!$4'$DI!$4'>DJ!vC1JO1SDK!vC?J!vC+K!vCO!$4'rDI!#]N$DL!$4'~!$4'0DLO2SDM!$4'$DN!$4'$DO!$4'$DP!$4'$DQ!#Gz@DQ!#>C,DQO!$4'~!$4'G!uL%R!$4'$DS!$4'$DT!$4'$DU!$4'$DV!#Gz$DW!$4'$DX!}>&!$#0%DZO1SD[!$2O/DYO1SD\!s:1XO1SD]!s:1WO1SD^!s:1VO1SD_!s:1UO1SD`!s:1TO1SDa!s:1SO1SDb!s:1RO1SDc!$4'5DcQ!$4'$DL!#7;$bQ3tQ!v-&O6QDa!s6$S!$4'&D`!s6$T!$4'&D_!s6$U!$4'&D^!s6$V!#En&D]!s6$W!$4'&D\Q3vQ!v^&O6QD[Q3wQDY!#8S1Z!#8S%!+3W%!s6&!#8SKd!#[<9SDeeQDe!#En0D!%t=-D!%t=-!$4'm!}_$!$4'}DQ!#En$Df!$-R$D!'R@%D!$hZ%DiO1SDj!$-&/DhO1SDk!s:1gO1SDl!s:1fO1SDm!s:1QO1SDn!s:1PO1SDo!s:1OO1SDp!s:1NO1SDq!s:1MO1SDr!$4'5DrQ!$4'$!z`'q!yh$M!$4'&Dp!s6$N!$4'&Do!s6$O!$4'&Dn!s6$P!$4'&DsQDm!s9$Q!#Cb&Dl!s6$f!$0Y&Dk!zc$g!zc+j!zc$h!zc2i!zc&t!zc&i!zcQt!#4j9SDueQDue!xW=!x?$v!xW&!#K?%D!'#v%DyO1SD!'F[0DxO1SD!'F[0DwO1SD!'F[0DvO1SD!'F[,!xO%DsQD}!vP'!v0&|!s6$v!vP+{!vP$!#F|'Dz!vP$!+NE1D!+NE%D~!vP&!+NEPD~!vP;E0eQE0!$4'qDI!vp%E1O!#rz~!#rz/E1O2SE!#=i$SE3!#rz$E4!#rz$E5!#rz$E6!#<R@E6!#5#,E6O!#rz~!#rzG!uL%7!#rz$E8!#rz$E9!#rz$E:!#Bj$E;!#<R$E<!#rz$E!#K{%E!#K{%E?O1SE@!#qF/E>O1SEA!s:1=O1SEB!s:1<O1SEC!s:1;O1SED!s:1:O1SEE!s:19O1SEF!s:18O1SEG!s:17O1SEH!#rz5E!,1o$!u~%O6QEGQ3tQ!v-&O6QEF!s6$8!#rz&EE!s6$9!#rz&ED!s6$:!#rz&EC!s6$;!#<R&EB!s6$<!#rz&EAQ3vQE!#N#'E@Q3wQE!#N#1E!#N#%E!#k=%E!#N#PEI!#F?9SEJeQEJ!#<R0E;!zQ/;O!#rzw!}_%!#rz|E6!#<R$E!#mI%E!#mI%E!#mI%ENO1SE!#mI0EMO1SE!#mI0ELO1SE!#mI0EKO1SE!+Ub0E6O1SE!+Ub/QE5O1SET!s:14O1SEU!s:13O1SEV!s:12O1SEW!#rz5E!,TM$a!z`+V!yh$2!#rz&EU!s6$3!#rz&ET!s6$4!#rz&ES!s6$5!#rz&EXQER!s9$6!#<R&EQ!s6$!#oP'EP!zc$!#oP'EO!zc$!#oP1E!#oP%EY!zc&!#oPPEY!#oP:EZeQEZe!xW=!x?$[!xW&!+Tz%E!&xX%E^O1SE!+Tn0E]O1SE!+Tn0E\O1SE!+Tn0E[O1SE!+Tn,!xO%EXQEb!vP'!v0&a!s6$[!vP+`!vP$!+T&'E_!vP$!&v,1E!&v,%Ec!vP&!&v,PEc!vP<deQEd!$4'~!$4'sD!$F6%Ee!$4'>Ef!#U[/EfO1SEg!#U[=Ef!#4{&Eg!#XxO!$4'qEe!#U[$Eh!#@/~!#@/1hO2SEi!#@/%j!#@/%k!#@/%l!#@/%m!#@/Am!#8\-mO!#@/~!#@/H!uL$n!#@/%o!#@/%p!#@/%q!#@/%r!#@/%s!#@/%!%mz%E!$#0%EvO1SEw!#>S0uO1SEx!s:1tO1SEy!s:1sO1SEz!s:1rO1SE{!s:1qO1SE!+uE0EpO1SE!+uE0EoO1SE!+uE0EnO1SF0!#@/5F0!#@/&h!#3`$~Q3tQ!v-&O6QE}!s6$o!#@/'|!s6$p!#@/'{!s6$q!#@/'z!s6$r!#@/'y!s6$s!#@/'xQ3vQE!%oR'EwQ3wQE!%&31E!%&3%F!&Z+%E!%&3PF1!#@/:F2eQF!&Z+1E!+WY-E!+WY-!#@/nh!#@/~AQEm!#@/$F3!#:V$F!,>+%F!,>+%F6O1SF!&<$0F5O1SF!&<$0F4O1SF9!s:13O1SF!%+p0EmO1SF!%+p0ElO1SF!%+p0EkO1SF!%+p0EjO1SF>!s:1iO1SF?!#@/5F?!#@/&!z`%F>!yh$i!#@/&F=!s6$j!#@/&F<!s6$k!#@/&F;!s6$l!#@/&F@QF:!s9$m!#@/&F9Q3tQ!vY&O6QF8Q3vQF!,=?'F7Q3wQF!,=?1F!,=?%F!'k7%F!,=?PFA!#<]:FBeQFBe!xW=!x?$C!xW&!+4D%F!$ZO%FFO1SF!+v40FEO1SF!+v40FDO1SF!+v40FCO1SF!+v4,!xO%F@QFJ!vP'!v0&I!vP$C!vP+H!vP$!+3T'FG!vP$!+3T1F!+3T%FK!vP&!+3TPFK!vP<LeQFL!$4'qE!$P~%FMO!$4'~!$4'/FMO2SFN!$4'$FO!$4'$FP!$4'$FQ!$4'$FR!#<R@FR!#5#,FRO!$4'~!$4'G!uL%S!$4'$FT!$4'$FU!$4'$FV!#Bj$FW!#<R$FX!$4'$F!#k#%F!#zp%F[O1SF\!$1=/FZO1SF]!s:1YO1SF^!s:1XO1SF_!s:1WO1SF`!s:1VO1SFa!s:1UO1SFb!s:1TO1SFc!s:1SO1SFd!s:,!$3a$CrQFdQ!$1w$FM!|'%c!|K$S!$1w&Fb!s6$T!$1w&Fa!s6$U!$1w&F`!s6$V!$1w&F_!s6$W!#<R&F^!s6$X!$1w&F]!}C$!#jw'F\!}C$!&~91F!&~9%Fe!}C&!&~9PFe!#F?9SFfeQFf!#<R0F!+74-FWO!$1ww!}_$!$1w}FR!#<R%g!$&:$F!#k#%Fi!s-&jO1SFk!$%j/FiO1SFl!s:1hO1SFm!s:1gO1SFn!s:1RO1SFo!s:1QO1SFp!s:1PO1SFq!s:1OO1SFr!s:1NO1SFs!s:,!$1U$D8QFs!z`$`!z`+r!yh$N!$/k&Fq!s6$O!$/k&Fp!s6$P!$/k&Fo!s6$Q!$/k&FtQFn!s9$R!#<R'm!s6$g!$+A&Fl!zc$!#jw'Fk!zc$i!zc2j!zc&u!zc&j!zcQu!#4j9SFveQFve!xW=!x?$w!xW&!#k#%F!%ls%FzO1SF!$6z0FyO1SF!$6z0FxO1SF!$6z0FwO1SF!$6z,!xO%FtQF~!vP'!v0&}!s6$w!vP+|!vP$!#jw'F{!vP$!%jK1F!%jK%G0!vP&!%jKPG0!vP;G1eQG1!'k/~!'k/4!%BuW!~|7!%BD-;!#C^$QAEO2Q!%AB%AGO2QAHO2QAIO2QAJO2SG2!#Us/G2O1SG3!#Us=G2!#5;&G3!#<aN!%@7,!#4C7!%@2k!v87!$3&-;!'HU%G4!$3&CG!'n30G5O1SG!'n3>G!'n3'G!'n3PG!v;A6O!$2}q!vC7!$2z'G4!$2z$G7!$2z>G!/#t0G8O1SG!/#t>G!&6y'G!/#tO!#:r,!$2ubG7!#\@$G:O!&#a~!&#a%33QG:O2SG;!$2r$G<!$2r$G=!$2r$G>!$2r$G?!#Fi@G?!#?>,G?O!$2rZ!$2mL!uD72r!uD&@!$2j$GA!$2j$GB!$2j$GC!$2j$GD!#Fa$GE!$2j$G!#c'%GGO1SGH!$1-/GFO1SGI!s:1EO1SGJ!s:1DO1SGK!s:1CO1SGL!s:1BO1SGM!s:1AO1SGN!s:1@O1SGO!$2N5GOQ!$2N$G:O2O6QGNQ3tQ!uj&O6QGM!s6$A!$2N&GL!s6$B!$2N&GK!s6$C!$2N&GJ!s6$D!#FE&GI!s6$E!$2N&GHQ3wQG!%%o1G!%%o%GP!#:~$G!%%oPGP!#YO9SGQeQGQ!#F50GD!yu/DO!#F5]!{l8O!vj$!$2;G!$26L!t%$G?!#F&$GR!$+Z$G!+|I%GTO1SG!&?[0GSO1SG!&?[0GRO1SG!&?[0G?O1SGX!s:1>O1SGY!s:1=O1SGZ!s:1<O1SG[!s:1;O1SG\!$1o5G!&`,$3!z%+[!y1$;!$1o&GZ!s6$<!$1o&GY!s6$=!$1o&GX!s6$>!$1o&G]QGW!s9$?!#Ef&GV!s6$R!$-E&GU!z+$!-Je1G!-Je%G^!z+&!-JePG^!#3\9SG_eQG_e!x$:!wp$`!x$&!$_k%GbO1SG!&?M0GaO1SG!&?M0G`O1SG!&?M,!wx%G]QGe!uy'!uY%Gd!s6$`!uy+c!uy$!%ID1G!%ID%G!&?,%G!%IDPG!&?,;GgeQGg!$10qG!#@Q&!#p#s!}w74aQGhO2SG!#o|%G!#o|%G!#o|%G!#o|%G!#o|AG!#o|-G!#o|\!#owL!uD75j!uD&!#ot%G!#ot%G!#ot%G!#ot%G!#ot%G!#ot%G!#ot%GuO1SGv!#n8/GtO1SG!#p$0GsO1SG!#p$0GrO1SG!#p$0GqO1SG!#p$0GpO1SG!#p$0GoO1SG!#p$0GnO1SG}!#oX5G}Q!#oX$G!#gv$G|!{l$!#oX'G{!s6$!#oX'Gz!s6$!#oX'Gy!s6$!#oX'Gx!s6$!#oX'Gw!s6$!#oX'Gv!|d$!&`+1G!&`+%G!$:n%G!&`+PG~!#Cs9SH0eQH0!#:e1!#oH-Gr!#:er2r!vj$!#oEG!#o@L!t%$G!#o=%H1!#id$H!sn%SH3O1SH4!#i4/H2O1SH!'+s0H1O1SH!'+s0GmO1SH!#oq0GlO1SH!#oq0GkO1SH!#oq0GjO1SH!#oq0GiO1SH;!#ny5H;Q!#ny$!z%&H:!y1$!#ny'H9!s6$!#ny'H8!s6$!#ny'H7!s6$!#ny'H<QH6!s9$!#ny'H5Q3tQ!v=&O6QH4Q3wQ!vE&!z++H3!z+%H=!z+%!s6&!z+KH=!#3\9SH>eQH>e!x$:!wp$?!x$&!&f_%HAO1SH!%$X0H@O1SH!%$X0H?O1SH!%$X,!wx%H<QHD!uy'!uY%HC!uy$?!uy+B!uy$!,@F1H!,@F%HE!uy&!,@FPHE!uy<FeQHF!$/C~!$/CS!}[8N!#Qy,!wO$G!$/@>HH!#Qy/HHO1SHI!#Qy=H!'%<'HI!#U6OY!~zA!$/;MHG!#Qy$HJ!#>:~!#>:,HJO2SHK!#>:$HL!#>:$HM!#>:$HN!#>:$HO!#>:@HO!#7C,HOO!#>:~!#>:?!uD%P!#>:$HQ!#>:$HR!#>:$HS!#>:$HT!#>:$HU!#>:$H!'=8%HWO1SH!+_q0HVO1SH!+_q0HUO1SH!+_q0HTO1SH!+_q0HSO1SH!+_q0HRO1SH!+_q0HQO1SH^!s:1PO1SH_!#>:5H_!#>:%H!$r~$H^Q3tQ!uj&O6QH]!s6$Q!#>:&H\!s6$R!#>:&H[!s6$S!#>:&HZ!s6$T!#>:&HY!s6$U!#>:&HXQ3wQHV!#491W!#49%`!#49%W!#49P`!#>:;aeQHa!#>:0HT!yu/TO!#>:t!|}%!#>:tHO!#>:%b!#98%!'Vv%HdO1SHe!#8|0cO1SHf!s:1bO1SH!%ON0HOO1SH!%ON0HNO1SH!%ON0HMO1SH!+_D0HLO1SH!+_D0HKO1SHl!#>:6l!#>:%!z%'k!y1$K!#>:'j!s6$L!#>:'i!s6$M!#>:'h!s6$N!#>:'mQHg!s9$O!#>:'f!s6$b!#;?'e!z+$c!z+2d!z+&!,#a%!s6&!z+Ln!#;?;oeQHoe!x$:!wp$p!x$&q!s6&rO1SH!'Ni0HqO1SH!'Ni0HpO1SH!'Ni,!wx%HmQHu!uy'!#>:%t!s6$p!uy+s!uy$q!uy2r!uy&!+9]%!s6&!uyLv!uy<weQHw!$,NqH!-E/%HxO!$,Nq!}w8`QHxO2SHy!$,K$Hz!$,K$H{!$,K$H|!$,K$H!+9WAH!+9W-H!+9WQ!$,K,!$,FL!uD8N!uD&~!$,C$I0!$,C$I1!$,C$I!#@m%I!+9G%I4!$,C$I!$;,%I6O1SI7!$'_/I5O1SI8!s:14O1SI9!s:13O1SI:!s:12O1SI;!s:11O1SI<!s:10O1SI=!s:0H~O1SI>!$,#5I>Q!$,#$H!#dx$I=!{l$~!$,#&I<Q3tQ!ur&O6QI;!s6$1!$,#&I:!s6$2!$,#&I9!s6$!+8g'I8!s6$4!$,#&I7Q3wQI!$:^1I!$:^%I!&AO%I!$:^PI?!#Cs9SI@eQI@!#:e0I!'02-I3!#:er5j!vj$!$+lG!$+gL!t%$H!+81%IA!$#3$I!-4O%ICO1SID!#~[/IBO1SIE!s:1AO1SIF!s:0H}O1SIG!s:1|O1SIH!s:1{O1SII!s:1zO1SIJ!s:1yO1SIK!$+H5IK!z%$`!z%+J!z%$y!$+H&II!s6$z!$+H&IH!s6${!$+H&IG!s6$|!$+H&ILQIF!s9$!+7Q'IE!z+$A!$$v&ID!z+$!-1/1I!-1/%I!,Jh%I!-1/PIM!#3\9SINeQINe!x$:!wp$O!x$&!&B=$SIQO1SIR!wl1PO1SIS!s:1OO1SIT!s:,!wx%ILQIT!uy'!uY%IS!uy$O!uy+R!uy$P!uy2Q!uy&!+:+%!s6&!uyLU!uy<VeQIV!%4N~!%4Na!#897!$$G,>!%Xy%IW!$$GCIX!#R7/IXO1SIY!#R7=I!/IE'IY!#:rO!$$G~!$$GSIW!$$G$IZ!$$G>I[!v;1[O1SI\!v;?!&f2'I\!v;O!$$GmIZ!#UL$I]!$$G~!$$G,I]O2SI^!$$G$I_!$$G$I`!$$G$Ia!$$G$Ib!#Ae@Ib!#:n-bO!$$G~!$$G?!uD%c!$$G$Id!$$G$Ie!$$G$If!$$G$I!$c3$SIh!$$G$I!$@@%IjO1SI!,NM0IiO1SI!,NM0IhO1SIm!s:1gO1SIn!s:1fO1SI!,n$0IeO1SI!,n$0IdO1SI!,n$0IcO1SIr!$$G5IrQ!$$G$I!-F-$IqQ3tQ!uj&O6QIp!s6$d!$$G&Io!s6$e!$$G&In!s6$f!$$G&Im!s6$g!#Ae'l!s6$h!$$G&IkQ3wQI!$?q1I!$?q%I!%RO%I!$?qPIs!#SB9SIteQI!%RO1Ig!yu/gO!$$Gt!|}$!$$GuIb!#Ae%u!#{E$I!%RD%IwO1SI!&?10IvO1SI!&?10IuO1SI!%-C0IbO1SI!%-C0IaO1SI!%-C0I`O1SI!,Mx0I_O1SI!,Mx0I^O1SJ0!$$G5J0Q!$$G$!z%'~!y1$^!$$G&I}!s6$_!$$G&I|!s6$`!$$G&I{!s6$a!$$G&J1QIz!s9$b!#Ae'y!s6$u!#}L&Ix!z+$v!z+2w!z+%J2!z+&w!z+PJ!#3\:SJ3eQJ3e!x$:2O2SJ4!x$%J!#Mj%J6O1SJ!,oE0J5O1SJ!+<x0J4O1SJ!+<x,!wx%J1QJ9!uy'!uY%J8Q3tQ!t6&O6QJ7Q3wQJ!#Kf1J!#Kf%J!%R_%J!#KfPJ:!uy<;eQJ;!$$GqI!$WM%J<O!#i3~!#i3+J<O2SJ=!#i3$J>!#i3$J?!#i3$J@!#i3$JA!#:e@JA!#3n,JAO!#i3~!#i3?!uD%B!#i3$JC!#i3$JD!#i3$JE!#@m$J!07}$SJG!#i3$J!'`Y%JIO1SJ!&>s0JHO1SJ!&>s0JGO1SJ!&>s0JFO1SJ!&>s0JEO1SJ!&>s0JDO1SJ!&>s0JCO1SJP!s:1BO1SJQ!#i35J!-vM$!ub%O6QJP!{l$B!#i3&JO!s6$C!#i3&JN!s6$D!#i3&JM!s6$E!#i3&JL!s6$!0;1%6QJK!s6$G!#i3&JJ!|d$!+?R1J!+?R%JR!|d&!+?RPJR!#Cs9SJSeQJS!#:e0J!/xp-JFO!#i3t!|}%!#i3tJA!#:e$JT!#d1$J!&>d%JVO1SJ!&>d0JUO1SJ!&>d0JTO1SJ!&>d0JAO1SJ!&>d0J@O1SJ!&>d0J?O1SJ!&>d0J>O1SJ!&>d0J=O1SJ^!#i35J^Q!#i3$!z%']!y1$=!#i3&J\!s6$>!#i3&J[!s6$?!#i3&JZ!s6$@!#i3&J_QJY!s9$A!#:e&JX!s6$T!#f8&JW!z+$!&>@1J!&>@%J!#p9%J!&>@PJ`!#f8:JaeQJae!x$:!wp$!#n5%J!#n5%JdO1SJ!#n50JcO1SJ!#n50JbO1SJ!#n5,!wx%J_QJg!uy'!#:e%f!s6$!#l-'Je!uy$!#l-1J!#l-%Jh!uy&!#l-PJh!uy<ieQJi!$$G~!$$GpIW!wO&j!$$G>J!-Yy0JkO1SJ!-Yy>J!+`b'J!-YyP!$$GlJ!-Yj%Jm!#>:~!#>:-mO2SJn!#>:%o!#>:%p!#>:%q!#>:%!-YaAJ!$8d-J!-YaQ!#>:o!uD$s!#>:%t!#>:%u!#>:%v!#>:%!-YI%Jx!#>:%!$eb%JzO1SJ!$>O0JyO1SJ!$>O0JxO1SJ!%/Q0JwO1SJ!%/Q0JvO1SK!&>F0JuO1SK!&>F0JtO1SK!&>F0JsO1SK3!#>:5K3!#>:&!#=r$K2Q3tQ!uj&O6QK1!s6$t!#>:&K0!s6$u!#>:'~!s6$v!#>:'}!s6$!-XM'J|!s6$x!#>:'{Q3wQJ!$gB1J!$gB%K4!#49%!$gBPK4!#>::K5eQK5!#>:1!-Wu-J!-Wu_!yN72r!vj$!#>:w!-WT%K6!#98$K!$Jr%K8O1SK!$>O0K7O1SK!$>O0K6O1SK!%/B0JrO1SK!%/B0JqO1SK!%/B0JpO1SK!%/B0JoO1SK!&>70JnO1SK@!#>:5K@!#>:&!ya&?!y1$n!#>:&K>!s6$o!#>:&K=!s6$p!#>:&K<!s6$q!#>:&KAQK;!s9$!-VX'K:Q3tQ!v=&O6QK9Q3wQK!,,/1K!,,/%K!/E_%K!,,/PKB!#;?:KCeQKCe!x$:!wp$D!x$&!%/;%KFO1SK!%/;0KEO1SK!%/;0KDO1SK!%/;,!wx%KAQKI!uy'!uY%KH!uy$D!uy+G!uy$!%-o1K!%-o%KJ!uy&!%-oPKJ!uy<KeQKK!$$GqJ!-TK%KLO!$$G~!$$G+KLO2SKM!$$G$KN!$$G$KO!$$G$KP!$$G$K!%ruAK!%ru-K!%ruQ!$$Gn!uD%R!$$G$KS!$$G$KT!$$G$KU!#@m$K!%rm%KW!$$G$K!%rm%KYO1SKZ!$##/KXO1SK[!s:1WO1SK!%/+0KVO1SK!%/+0KUO1SK!%/+0KTO1SK!%/+0KSO1SK!%/+0KRO1SKa!$$G5KaQ!$$G$K!%jo$K`!{l$R!$$G&K_!s6$S!$$G&K^!s6$T!$$G&K]!s6$U!$$G&K\!s6$!%rQ'K[!s6$W!$$G&KZ!|d$X!|d2Y!|d&b!|d&Y!|dQb!#Cs9SKceQKc!#:e0K!%rA-KVO!$$Gt!|}$!$$GuK!%r6%Kd!#{E$K!%:-%KfO1SKg!#{1/KeO1SKh!s:1dO1SKi!s:1QO1SKj!s:1PO1SK!%-u0KOO1SK!%-u0KNO1SK!%-u0KMO1SKn!$$G5K!&@W$`!z%+m!y1$M!$$G&Kl!s6$N!$$G&Kk!s6$O!$$G&Kj!s6$P!$$G&KoQKi!s9$!%qr'Kh!s6$d!#}L&Kg!z+$!&ei1K!&ei%K!'V;%K!&eiPKp!#3\9SKqeQKqe!x$:!wp$r!x$&!-:4%KtO1SKu!v`1sO1SKv!s:1rO1SKw!s:,!wx%KoQKw!uy'!#:e%v!s6$r!uy+u!uy$s!uy2t!uy&x!uy&t!uyQx!uy<yeQKy!'Lq~!'LqG!$%/<!~<N!1+E$!1&K&2O!0r/'KzQ1!1+Y1!1/#'!~e%t!/Mj%!v:$!0su1!s:$!'Go&O!16fE1!'JQ%1O!16fU!u,,!16fBKzQ1!16fH!ss$WQ!1+vJ!sU$!0zOL!sU$!16fC2!vx4!s:&!vx/!s?0[!s?;!'Kc&O2SK{!v^'1Q1gQK{O1SK|!#WR=K{!#9C&K|!#@5N!'K`$!u;,!ub/!zo%SK!$3S$QK}!sd-!'Qt9SK~!}>'1O1O3eQ14!{5'f1QK~O!,{W/0!|6'!sM/0g01FCf1f0O2O3ei271spB0127i283gzh!s3$8o").
Qed.

(** the state a loop ends with, either way *)
Definition el_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (t, _, _) => t | inr t => t end.
Definition sl_st (r : (deflate_state * Z) + deflate_state) : deflate_state :=
  match r with inl (t, _) => t | inr t => t end.

Lemma wk_extra_loop : forall f gzh s beg lft, wproj (el_st (extra_loop f gzh s beg lft)) = wproj s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft; [reflexivity|].
  rewrite extra_loop_S. cbv zeta. ifs; cbv beta iota; cbn [el_st]; rewrite ?IH; unfold ex_fill; cbv zeta;
    autorewrite with wpdb; reflexivity.
Qed.

Lemma wk_str_loop : forall f gzh str s beg, wproj (sl_st (str_loop f gzh str s beg)) = wproj s.
Proof.
  induction f as [|f IH]; intros gzh str s beg; [reflexivity|].
  rewrite str_loop_S. unfold str_room. cbv zeta. ifs; cbv beta iota; cbn [sl_st]; rewrite ?IH;
    autorewrite with wpdb; reflexivity.
Qed.

Lemma wk_extra : forall gzh s, wkeep s (deflate_extra_state gzh s).
Proof.
  intros gzh s. unfold wkeep, deflate_extra_state. destruct (negb (ds_status s =? EXTRA_STATE)); [reflexivity|].
  destruct (gzh_extra gzh); [| cbv beta iota; cbn [fst]; autorewrite with wpdb; reflexivity].
  cbv zeta.
  match goal with |- context [extra_loop ?f gzh s ?b ?l] =>
    pose proof (wk_extra_loop f gzh s b l) as W; destruct (extra_loop f gzh s b l) as [[[t bb] ll] | t] end;
    cbn [el_st] in W; cbv beta iota; cbn [fst]; autorewrite with wpdb; exact W.
Qed.

Lemma wk_name : forall gzh s, wkeep s (deflate_name_state gzh s).
Proof.
  intros gzh s. unfold wkeep, deflate_name_state. destruct (negb (ds_status s =? NAME_STATE)); [reflexivity|].
  destruct (gzh_name gzh); [| cbv beta iota; cbn [fst]; autorewrite with wpdb; reflexivity].
  cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (wk_str_loop f gzh str s b) as W; destruct (str_loop f gzh str s b) as [[t bb] | t] end;
    cbn [sl_st] in W; cbv beta iota; cbn [fst]; autorewrite with wpdb; exact W.
Qed.

Lemma wk_comment : forall gzh s, wkeep s (deflate_comment_state gzh s).
Proof.
  intros gzh s. unfold wkeep, deflate_comment_state. destruct (negb (ds_status s =? COMMENT_STATE)); [reflexivity|].
  destruct (gzh_comment gzh); [| cbv beta iota; cbn [fst]; autorewrite with wpdb; reflexivity].
  cbv zeta.
  match goal with |- context [str_loop ?f gzh ?str s ?b] =>
    pose proof (wk_str_loop f gzh str s b) as W; destruct (str_loop f gzh str s b) as [[t bb] | t] end;
    cbn [sl_st] in W; cbv beta iota; cbn [fst]; autorewrite with wpdb; exact W.
Qed.

Lemma wk_hcrcst : forall gzh s, wkeep s (deflate_hcrc_state gzh s).
Proof. intros gzh s. unfold wkeep, deflate_hcrc_state, need_room. cbv zeta. ifs; wp_fin. Qed.

(** a chain step: the first step keeps the fields, and so does every continuation *)
Lemma wk_bind : forall s (r : deflate_state * option Z) (K : deflate_state -> deflate_state * option Z),
  wkeep s r -> (forall t, wkeep t (K t)) ->
  wkeep s (match r with (t, Some rc) => (t, Some rc) | (t, None) => K t end).
Proof. intros s [t [rc|]] K W KW; unfold wkeep in *; cbn [fst] in *; [exact W | rewrite KW; exact W]. Qed.

Lemma wk_from_extra : forall gzh s, wkeep s (from_extra gzh s).
Proof.
  intros gzh s. unfold from_extra. apply wk_bind; [apply wk_extra|].
  intros v. unfold from_name. apply wk_bind; [apply wk_name|].
  intros w. unfold from_comment. apply wk_bind; [apply wk_comment|].
  intros x. apply wk_hcrcst.
Qed.

Lemma wk_trans : forall {A} s s0 (r : deflate_state * A), wproj s0 = wproj s -> wkeep s0 r -> wkeep s r.
Proof. intros A s s0 r E W. unfold wkeep in *. rewrite W. exact E. Qed.

Lemma wk_f3g : forall gzh s, wkeep s (f3g_spec gzh s).
Proof.
  intros gzh s. unfold f3g_spec. cbv zeta.
  set (s0 := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then set_status s BUSY_STATE else s).
  assert (W0 : wproj s0 = wproj s) by (unfold s0; ifs; autorewrite with wpdb; reflexivity).
  clearbody s0. apply (wk_trans s s0 _ W0).
  apply wk_bind; [destruct (ds_status s0 =? INIT_STATE); [apply wk_zlib | reflexivity]|].
  intros t. apply wk_bind; [destruct (ds_status t =? GZIP_STATE); [apply wk_gzipg | reflexivity]|].
  intros u. apply wk_from_extra.
Qed.

(** the state each phase hands on *)
Definition f2_st (o : f2_out) : deflate_state := match o with F2Ret a _ => a | F2Hdr a => a | F2Fin a => a end.
Definition fo_st (o : front_out) : deflate_state :=
  match o with FrontRet a _ => a | FrontBlocks a => a | FrontIdle a => a end.

Lemma wk_f2 : forall s f, wproj (f2_st (f2_spec s f)) = wproj s.
Proof. intros s f. unfold f2_spec, err_return. cbv zeta. ifs; cbv beta iota; cbn [f2_st]; autorewrite with wpdb; reflexivity. Qed.

Lemma fo_boi : forall s f, fo_st (blocks_or_idle s f) = s.
Proof. intros s f. unfold blocks_or_idle. ifs; reflexivity. Qed.

Lemma wk_front : forall gzh s f, wproj (fo_st (front_spec_g gzh s f)) = wproj s.
Proof.
  intros gzh s f. unfold front_spec_g.
  destruct (f1_spec s f) as [[a c]|] eqn:F1.
  - cbn [fo_st]. revert F1. unfold f1_spec, err_return. ifs; intros F1; first [discriminate | injection F1 as <- <-; autorewrite with wpdb;
      reflexivity].
  - pose proof (wk_f2 s f) as W2. destruct (f2_spec s f) as [a c | a | a]; cbn [f2_st] in W2.
    + exact W2.
    + pose proof (wk_f3g gzh a) as W3. unfold wkeep in W3.
      destruct (f3g_spec gzh a) as [b [rc|]]; cbn [fst] in W3; cbn [fo_st]; rewrite ?fo_boi; congruence.
    + rewrite fo_boi. exact W2.
Qed.

Lemma wk_tail : forall s f, wkeep s (core_tail s f).
Proof.
  intros s f. unfold wkeep, core_tail. ifs; [reflexivity | reflexivity |].
  rewrite trailer_puts. cbv zeta. ifs; cbn [fst]; autorewrite with wpdb; reflexivity.
Qed.

(* ===================================================================== *)
(** ** The front twin *)
(* ===================================================================== *)

(** the control fields DRELh makes equal *)
Lemma dr_ctl : forall hb s1 s2, DRELh hb s1 s2 ->
  ds_status s2 = ds_status s1 /\ ds_pending s2 = ds_pending s1 /\ ds_pending_out s2 = ds_pending_out s1
  /\ ds_last_flush s2 = ds_last_flush s1 /\ ds_bi_valid s2 = ds_bi_valid s1 /\ ds_strm s2 = ds_strm s1
  /\ ds_wrap s2 = ds_wrap s1 /\ ds_lookahead s2 = ds_lookahead s1 /\ ds_strstart s2 = ds_strstart s1
  /\ ds_pending_buf_size s2 = ds_pending_buf_size s1 /\ ds_gzhead s2 = ds_gzhead s1.
Proof. intros hb s1 s2 [CORE _]. unfold dcoreq in CORE. injection CORE; intros; repeat split; assumption. Qed.

Lemma f1_twin : forall hb s1 s2 f, DRELh hb s1 s2 ->
  match f1_spec s1 f, f1_spec s2 f with
  | Some (a1, c1), Some (a2, c2) => c2 = c1 /\ DRELh hb a1 a2
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros hb s1 s2 f DR. pose proof (dr_ctl _ _ _ DR) as (Es & _ & _ & _ & _ & Em & _).
  unfold f1_spec, err_return. rewrite (deflateStateCheck_rel _ _ _ DR), Es, Em.
  ifs; cbv beta iota; first [exact I | split; [reflexivity | first [exact DR | rewrite <- Em; apply set_strm_relh; exact DR]]].
Qed.

(** the first twin's light facts at the call's entry (srep_def / DEQs / dinv fields; S6.4 names their sources).
    E15 (                   ): a call can enter mid-header (an earlier call returned Z_OK at EXTRA..HCRC), so no
    header state is excluded; bi_valid < 8 in every header state (op_def_prime resets a mid-header stream first) *)
Definition LF (s : deflate_state) : Prop :=
  0 <= ds_pending_out s /\ 0 <= ds_pending s /\ ds_pending_out s + ds_pending s <= ds_pending_buf_size s
  /\ ds_pending_buf_size s = arr_len (ds_pending_buf s) /\ 16 <= ds_pending_buf_size s /\ ds_pending_buf_size s + 4 < 2 ^ 32
  /\ 0 <= ds_bi_valid s <= 16
  /\ (8 * (ds_pending_out s + ds_pending s) + ds_bi_valid s <= 8 * ds_pending_buf_size s
      \/ ds_bi_valid s < 8)
  /\ (ds_pending_out s <> 0 -> ds_bi_valid s < 8)
  /\ (ds_pending s = 0 -> ds_pending_out s = 0)
  /\ 0 <= cs_avail_out (ds_strm s)
  /\ (ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE \/ ds_status s = EXTRA_STATE \/ ds_status s = NAME_STATE
      \/ ds_status s = COMMENT_STATE \/ ds_status s = HCRC_STATE -> ds_bi_valid s < 8).

Lemma bf_po : forall s, ds_pending_out (bi_flush s) = ds_pending_out s.
Proof. intros s. unfold bi_flush, put_short, put_byte. ifs; reflexivity. Qed.

Lemma bf_len : forall s, arr_len (ds_pending_buf (bi_flush s)) = arr_len (ds_pending_buf s).
Proof. intros s. unfold bi_flush, put_short, put_byte. ifs; cbv zeta; cbn; rewrite ?arr_len_set; reflexivity. Qed.

Lemma fp_len : forall s, arr_len (ds_pending_buf (flush_pending s)) = arr_len (ds_pending_buf s).
Proof.
  intros s. unfold flush_pending, tr_flush_bits. rewrite <- (bf_len s). set (t := bi_flush s). clearbody t. cbv zeta.
  ifs; reflexivity.
Qed.

(** a flush that leaves nothing pending leaves pending_out at 0 *)
Lemma fp_po0 : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_pending s -> (ds_pending s = 0 -> ds_pending_out s = 0) ->
  ds_pending (flush_pending s) = 0 -> ds_pending_out (flush_pending s) = 0.
Proof.
  intros s Hb Hp P0. pose proof (bi_flush_counts s Hb) as (P1 & _). pose proof (bf_po s) as PO.
  assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
  unfold flush_pending, tr_flush_bits. set (t := bi_flush s) in *. clearbody t. cbv zeta.
  destruct (_ =? 0) eqn:L0.
  - intros Q. rewrite PO. apply P0. lia.
  - match goal with |- context [if ?c =? 0 then _ else _] => destruct (Z.eqb_spec c 0) as [Z0 | Z0] end;
      cbn; intros Q; [reflexivity | exfalso; apply Z0; exact Q].
Qed.

(** the first twin after f2 (the checks and the pending flush), against the call's entry state [s] *)
Definition F2O (s a : deflate_state) : Prop :=
  ds_pending a = 0 /\ ds_pending_out a = 0 /\ 0 <= ds_bi_valid a <= 16
  /\ (ds_bi_valid a < 8 \/ ds_bi_valid a = ds_bi_valid s)
  /\ ds_status a = ds_status s /\ cs_avail_in (ds_strm a) = cs_avail_in (ds_strm s) /\ ds_lookahead a = ds_lookahead s
  /\ ds_gzindex a = ds_gzindex s /\ ds_strstart a = ds_strstart s /\ ds_gzhead a = ds_gzhead s /\ ds_wrap a = ds_wrap s
  /\ ds_pending_buf_size a = ds_pending_buf_size s /\ arr_len (ds_pending_buf a) = arr_len (ds_pending_buf s)
  /\ 0 <= cs_avail_out (ds_strm a).

Definition F2R (hb : Z) (s1 : deflate_state) (o1 o2 : f2_out) : Prop :=
  match o1, o2 with
  | F2Ret a1 c1, F2Ret a2 c2 => c2 = c1 /\ DRELh hb a1 a2 /\ (ds_pending a1 = 0 -> ds_pending_out a1 = 0)
  | F2Fin a1, F2Fin a2 => DRELh hb a1 a2 /\ F2O s1 a1 /\ ds_status a1 = FINISH_STATE
  | F2Hdr a1, F2Hdr a2 => DRELh hb a1 a2 /\ F2O s1 a1 /\ ds_status a1 <> FINISH_STATE
  | _, _ => False
  end.

Lemma slf_proj : forall s v, ds_pending (set_last_flush s v) = ds_pending s /\ ds_pending_out (set_last_flush s v) = ds_pending_out s
  /\ ds_bi_valid (set_last_flush s v) = ds_bi_valid s /\ ds_strm (set_last_flush s v) = ds_strm s
  /\ ds_status (set_last_flush s v) = ds_status s /\ ds_lookahead (set_last_flush s v) = ds_lookahead s
  /\ ds_gzindex (set_last_flush s v) = ds_gzindex s /\ ds_strstart (set_last_flush s v) = ds_strstart s
  /\ ds_gzhead (set_last_flush s v) = ds_gzhead s /\ ds_wrap (set_last_flush s v) = ds_wrap s
  /\ ds_pending_buf_size (set_last_flush s v) = ds_pending_buf_size s
  /\ arr_len (ds_pending_buf (set_last_flush s v)) = arr_len (ds_pending_buf s).
Proof. intros [] v; repeat split; reflexivity. Qed.

Lemma err_proj : forall s e, ds_pending (fst (err_return s e)) = ds_pending s
  /\ ds_pending_out (fst (err_return s e)) = ds_pending_out s.
Proof. intros [] e; split; reflexivity. Qed.

Lemma f2_twin : forall hb s1 s2 f, DRELh hb s1 s2 -> LF s1 -> F2R hb s1 (f2_spec s1 f) (f2_spec s2 f).
Proof.
  intros hb s1 s2 f DR L. destruct L as (Lpo & Lp & Lpp & Lz & Lz16 & Lzw & Lb & Lpop & Lpob & Lpo0 & Lo & _).
  pose proof (dr_ctl _ _ _ DR) as (Es & Ep & Epo & Elf & Eb & Em & _).
  unfold f2_spec. cbv zeta. rewrite Elf.
  pose proof (set_last_flush_relh hb s1 s2 f DR) as DT.
  pose proof (slf_proj s1 f) as (Tp & Tpo & Tb & Tm & Ts & Tl & Tg & Tt & Th & Tw & Tz & Tlen).
  pose proof (dr_ctl _ _ _ DT) as (Es2 & Ep2 & _ & _ & _ & Em2 & _).
  set (t1 := set_last_flush s1 f) in *. set (t2 := set_last_flush s2 f) in *. clearbody t1 t2.
  rewrite Ep2, Em2.
  destruct (Z.eqb_spec (ds_pending t1) 0) as [P0 | P0]; cbn [negb].
  - (* nothing pending *)
    destruct ((cs_avail_in (ds_strm t1) =? 0) && (RANK f <=? RANK (ds_last_flush s1)) && negb (f =? Z_FINISH)) eqn:C5.
    + unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em2; apply set_strm_relh; exact DT|].
      cbn. rewrite Tp, Tpo. intros _. apply Lpo0. lia.
    + cbv beta iota. rewrite ?Es2, ?Em2.
      destruct ((ds_status t1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm t1) =? 0)) eqn:C4.
      * unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em2; apply set_strm_relh; exact DT|].
        cbn. rewrite Tp, Tpo. intros _. apply Lpo0. lia.
      * assert (FO : F2O s1 t1).
        { unfold F2O. rewrite Tp, Tpo, Tb, Tm, Ts, Tl, Tg, Tt, Th, Tw, Tz, Tlen. rewrite Tp in P0.
          repeat split; try lia; try reflexivity; try (right; reflexivity). }
        destruct (Z.eqb_spec (ds_status t1) FINISH_STATE) as [FI | FI]; cbn; (split; [exact DT | split; [exact FO | exact FI]]).
  - (* pending bytes: flush them *)
    rewrite Tp in P0.
    assert (Hb : 0 <= ds_bi_valid t1 <= 16) by (rewrite Tb; exact Lb).
    pose proof (flush_pending_counts t1 Hb ltac:(lia) ltac:(rewrite Tm; exact Lo) ltac:(lia)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    cbv zeta in Q1, Q2. rewrite Tp, Tm, Tb in Q1, Q2. rewrite Tm in Q3. rewrite Ts in Q4. rewrite Tl in Q5.
    pose proof (fp_keep t1) as (Kg & Kz & Kt & Kh & Kw). rewrite Tg in Kg. rewrite Tz in Kz. rewrite Tt in Kt.
    rewrite Th in Kh. rewrite Tw in Kw.
    pose proof (fp_len t1) as Klen. rewrite Tlen in Klen.
    assert (DU : DRELh hb (flush_pending t1) (flush_pending t2)).
    { destruct Lpop as [X | X].
      - apply flush_pending_relG; [exact DT | rewrite Tpo; exact Lpo | lia | exact Hb | rewrite Tpo, Tp, Tlen, <- Lz; lia
                                   | rewrite Tm; exact Lo | unfold POB; rewrite Tpo, Tb; exact Lpob].
      - (*          fewer than 8 bits held, the bit flush writes nothing (S6.1's header-state lemma) *)
        apply flush_pending_relh; [exact DT | rewrite Tpo; exact Lpo | lia | rewrite Tb; lia | rewrite Tm; exact Lo]. }
    pose proof (dr_ctl _ _ _ DU) as (Es3 & Ep3 & _ & _ & _ & Em3 & _).
    pose proof (fp_po0 t1 Hb ltac:(lia) ltac:(rewrite Tp, Tpo; intros; lia)) as PZ.
    set (u1 := flush_pending t1) in *. set (u2 := flush_pending t2) in *. clearbody u1 u2.
    assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s1) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
    rewrite ?Em3, ?Es3.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm u1)) 0) as [O0 | O0]; cbv beta iota; rewrite ?Es3, ?Em3.
    + split; [reflexivity|]. split; [apply set_last_flush_relh; exact DU|].
      pose proof (slf_proj u1 (-1)) as (Up & Upo & _). rewrite Up, Upo. exact PZ.
    + assert (U0 : ds_pending u1 = 0) by lia.
      destruct ((ds_status u1 =? FINISH_STATE) && negb (cs_avail_in (ds_strm u1) =? 0)) eqn:C4.
      * unfold err_return. cbv beta iota. split; [reflexivity|]. split; [rewrite <- Em3; apply set_strm_relh; exact DU|].
        cbn. intros _. exact (PZ U0).
      * assert (FO : F2O s1 u1).
        { pose proof (PZ U0). unfold F2O. repeat split; try lia; try congruence. }
        destruct (Z.eqb_spec (ds_status u1) FINISH_STATE) as [FI | FI]; cbn; (split; [exact DU | split; [exact FO | exact FI]]).
Qed.

(* ===================================================================== *)
(** ** The header pass twin *)
(* ===================================================================== *)

Local Ltac sne := unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE,
  FINISH_STATE in *; lia.

(** the first twin when the front hands deflate_blocks / the tail its state *)
Definition FO (a : deflate_state) : Prop :=
  ds_pending a = 0 /\ ds_pending_out a = 0 /\ 0 <= ds_bi_valid a <= 16
  /\ ds_pending_buf_size a = arr_len (ds_pending_buf a) /\ 16 <= ds_pending_buf_size a /\ 0 <= cs_avail_out (ds_strm a)
  /\ (ds_status a = BUSY_STATE \/ ds_status a = FINISH_STATE).

(** r16 (GZE in DEQs): the one bridge between DeflateDeqGz's GZE and DEQs' conjunct (            's               
    ZdDeqU states its own copy, so that it loads no DeflateDeqGz closure) *)
Lemma gze_deq_gze : forall s1 s2, GZE s1 s2 <-> deq_gze s1 s2.
Proof. intros s1 s2. reflexivity. Qed.
(** a pair whose first state is off the header states has GZE vacuously *)
Lemma gze_of_busy : forall a1 a2, ds_status a1 = BUSY_STATE \/ ds_status a1 = FINISH_STATE -> GZE a1 a2.
Proof. intros a1 a2 S. unfold GZE. intros X. exfalso. destruct S as [S | S]; rewrite S in X; destruct X as [X | [X | X]]; sne. Qed.
(** a step that keeps the status of the first twin and gzindex of both keeps GZE *)
Lemma gze_keep : forall s1 s2 a1 a2, ds_status a1 = ds_status s1 -> ds_gzindex a1 = ds_gzindex s1 ->
  ds_gzindex a2 = ds_gzindex s2 -> GZE s1 s2 -> GZE a1 a2.
Proof. intros s1 s2 a1 a2 S G1 G2 GE. unfold GZE in *. rewrite S, G1, G2. exact GE. Qed.

Definition F3R (hb : Z) (o1 o2 : deflate_state * option Z) : Prop :=
  match o1, o2 with
  | (a1, Some c1), (a2, Some c2) => c2 = c1 /\ DRELh hb a1 a2 /\ (ds_pending a1 = 0 -> ds_pending_out a1 = 0) /\ GZE a1 a2
  | (a1, None), (a2, None) => DRELh hb a1 a2 /\ FO a1
  | _, _ => False
  end.

Lemma zs3_keep : forall s, ds_bi_valid (zlib_s3_spec s) = ds_bi_valid s
  /\ ds_pending_buf_size (zlib_s3_spec s) = ds_pending_buf_size s /\ ds_status (zlib_s3_spec s) = BUSY_STATE.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqDeflateU ()) [] "#%NAp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g006kS11g007IS12g00EAS13g014gS14Q14f0g00W?S15g00H8S16g006KS17g0031S18Q11Q12Q13f0O1g009BS19O2!s2$HUS1:Q1:g00I2S1;Q!se$IRS1<Q1;g00JhS1=g00KES1>!sg&L`S1?g00M>S1@Q!s%$g00<>S1AO1O1S1BO1S1CO1S1DO2Q1?Q!s8%EO2O2Q!s:%;Q17Q18g00McS1Fg00N@S1Gg00N]S1Hg00P7S1If0O1O2g00QTS1Jg00R1S1Kf0O1!s}$@Q!tA'L!t&%9!s}%Q1JQ!sM/g00SKS1M!sU&O1S1N!th&AO1!sZ'2!sZ+!sC$L!sF$!sZ'S1On010!s#$20000!s4?!sh$O2S1Pg00T0S1QO2Q1P!sK-101S1RQ1=!t3'!s%+!tp&O1S1SO1S1Tg00UMS1UQ1RQ1TO2!t$%V!vg$!v:$ZRS1WQ1V!sq1S!sl'XO1S1Y!s\%ZO1Q!xk%S1[!un$7g01GgS1\g00?7S1]!w\$1HBS1^g00BKS1_g00CgS1`!sW$0f0Q!z8$!s%/f2Q15Q16!vi'!z0'2!t>+Q!y~$!xg$6Q!yt$!us$>!sI%!y&$!y66Q1FQ1GQ1HQ1If2O1O2!xI&!s\$!xc$S1a!xf32!x2+!xO62!xO/!xBWbQ!x=%b!x=3c!uH$TQ1UQ1c!wq-d!wq&Q1WQ1dQ!wR'eQ!}j$UmS1f!s1%W_S1gg00Y9S1hQ1e!x-%i!{Q'C!s6%j!x,%k!s|/k!s|&!wL$WQ!sZ&M!s%:X!yy'!s$,S1lO2S1m!s{/m!s{+e!ua3ng00[0S1oQ1hQ1n!~u$\LS1p!zQ&]gS1qO2S1rO1Q1^!x%$3Q1\Q!yv'I_S1sQ!sE%s!sE'!sB&KDS1t!sB&qO3O2O2f0!yj,1!{&-u!{&%!t$+Q1^Q1_Q1`!za63!za/f0!zO<3!zO6S1v!zR93!zR-3!zR+!zO33!z2&S1w!zR83!zRcx!zR&x!wo3y!zR-y!zR-z!xW/z!zR+{!vB$f!s+$g!xJ${O1S1|O1S1}Q!z9'~!sc/~!z92}Q!ya$20!sK-20!t0'21Q!yK%2!x5$!yF$Q!yA$2!}O$^!vp$!yA,Q1sQ!s@%s!s@'!s=%t!s=&!y7-a!x{N4!x{'!xs:4!xs723!xs+f0!xR34O!#3{=!sC'S24!xR[25!xR$S26!xA,26!xA,27!w7/7!w7+8!xA328O1S29O1S2:!xA'2;!sc/;!xA12:!xA&<!sK/<!t0+=!xA'=!xA3>!xA%4!xA5!s@$s!s@'!xA+>!xA0g001QS2?!x:'!~4@!x7%!}]%9!w3&@O2S2A!vV&B!vV-B!vV-C!xK&!s'$E!uR$C!uR$S2FO2S2G!v_4GO1S2HO1S2I!v_+J!sl&KO2S2L!sl$J!sl&MO2S2N!vk'I!vk&O!sW&PO2S2Q!sA$O!sW&RO2S2S!vt'S!vt&S2TO2S2UO1S2V!v1$!vo&f0!w'+S2W!w-0!{eI23Q!vI%X!vI&Y!vI-Y!vI-Z!xo/Z!xo+[!v@4[O1S2\O1S2]!v@+^!sc/^!yy2]!v4&_!sK/_!t0+`!v''`!yy3a!y_9a!y_&S2bO2O2i201zpB0120S2cQ!yi+2SO1S2dQ!s:0QO1S2e!s:1NO1S2f!s:1LO1S2g!s:1!y1$h!s:1EO1S2i!s:/f3O1!s6-sQ!xD%j!xD/!xB&!xI-k!x`0!uj&S2lQ!uZ%!uU'm!s}-!uU$nQ!s:0!uU$o!s:1!uU$p!s:1!uU$q!s:1!uU$r!s:1!uU$s!s:/!uU%!s6+q!uM&!u7-!u5&!u<-t!uP,!w}$u!uI/vg01L_S2w!v9,3O!#8|8!s?%!#8{%S2x!s?'q!s~&yO2g00_CS2z!sp,O2Q2wQ2xQ2yQ!s>&s!s>'!s5%!z&${O4O4S2|Q1tQ1_Q2U!s>&}O1g01M:S2~!s;'O6Q2sg01NQS30f3Q2DO2S31O6Q2rQ30Q2EQ2FO2S3!sP$q!s9$GQ2K!s`%p!s6$LQ2M!s6%o!s6$NQ2P!s6%n!s6$QQ2R!s6%jg01O_S33Q2SQ2T!s;$1sQ!tg&Q>S34!tg/ig01R_S35!tg+6O6Q2hQ35!tg,7O6Q2g!s9$!tg,f!s6$!tg,e!s6$!tg,d!s6$!tg,Vg01SkS38!tg/^!tg'UBS39!tg-1w!#=XM5!#=XA5!#=X63:!#=X/!#=@55O!#BiJ!#=/&3;!#64$3<!#64+3<!#64+3=!#5&,3=!#5&&3>!#6423>O1S3?O1S3@!#64&3A!sc/A!#6403@!#64$3B!sK/B!t0+C!#64%3C!#6413D!|L%5!#=/3!s@%s!s@'!#6N&!s=%!#BJ+!#53'!#9TH1;!w2,NO2S3EO2S3F!vV&G!vV-G!vV-H!wz&IO2S3J!uR$H!#;h$3KO2S3L!v_4LO1S3MO1S3N!v_+!#<V%3PO2S3Q!sl$!#<V%3RO2S3S!vk'N!vk&T!sW&UO2S3V!sA$T!sW&WO2S3X!vt'X!#=/&3!sC$ZO1S3[!#5B%!#=/,!vi$S3\!#=/G!{<13:Q!vI%]!vI&^!vI-^!vI-!#;}-3!#;}'3`!v@4`O1S3aO1S3b!v@+c!sc/c!yy2b!v4&!#Q{-3!#Q{'3e!v''e!yy3f!y_9f!#=/&3gO!#80+3h!yi,3XO1S3iQ!s:0VO1S3j!s:1SO1S3k!s:1QO1S3l!s:1!y+$m!s:1JO1S3n!s:/f4O1!s6-sQ!x?%o!x?/!x=&!xD-p!#=&1!s=&qQ!uU1r!s}-!uU$sQ!s:0!uU$t!s:1!uU$u!s:1!uU$v!s:1!uU$w!s:1!uU$x!s:/!uU%!s6+!#=&&!u7-!u5&!u<-yQ!#<u/3zQ2w!#=\%2tQ2y!#;e+!#@2$!#<4$t!#<4/!s>&!#<%$3{!#<%%3Z!y<&|O1Q2~!s6'O6Q3xQ30f4Q!~T%}O6Q3wQ30Q3JQ!~T%~O6Q3v!s9$LQ3!#9n$3u!s6$QQ3!#9n$3t!s6$SQ3U!s6%s!s6$VQ3W!s6%oQ33Q3XQ3Y!#;r&!tX$34!tX/nQ35!tX'40O6Q3mQ35!tX+41O6Q3l!s9$!tX,k!s6$!tX,j!s6$!tX,i!s6$!tX,[Q38!tX/^!tX&9!tX-24!#;^M6!#;^A6!#;^642!#;^/!#;A4!#;3&43!#48$44!#48+44!#48+45!#3-,45!#3-&46!#48246O1S47O1S48!#48&49!sc/9!#48048!#48$4:!sK/:!t0+;!#48%4;!#4814<!}h%6!#;33!s@%s!s@'!#4R&!s=%!#;3J!#7X31;!v_$NO2S4=O2S4>!vQ&?!vQ-?!vQ-@!wJ&AO2S4B!uM$@!#9g$4CO2S4D!vZ4DO1S4EO1S4F!vZ+G!sl&HO2S4I!sl$G!sl&JO2S4K!vf'F!vf&L!sW&MO2S4N!sA$L!sW&OO2S4P!vo'P!#;-&4!u=$RO1S4S!#3F%!#;-,!vd$S4T!#;-G!zd142Q!vI%U!vI&V!vI-V!vI-W!xj/W!xj+X!v@4XO1S4YO1S4Z!v@+[!sc/[!yt2Z!v4&\!sK/\!t0+]!v'']!yt3^!yZ9^!#;-&4_O!#6A+4`!yd,4PO1S4aQ!s:0NO1S4b!s:1KO1S4c!s:1IO1S4d!s:1!y+$e!s:1BO1S4f!s:/f5O1!s6-sQ!x?%g!x?/!x=&!xD-h!#;-1!s=&iQ!uU1j!s}-!uU$kQ!s:0!uU$l!s:1!uU$m!s:1!uU$n!s:1!uU$o!s:1!uU$p!s:/!uU%!s6+!#;-&!u7-!u5&!w{,!#;'/4qQ2w!#;]%3y!#;'15!#;'&!s@$!#;'+5!#;'-4r!#;'%4R!y9&s!#;'$!s6&O6Q4pQ30f5Q!~Q%tO6Q4oQ30Q4BQ!~Q%uO6Q4n!s9$DQ4H!s[%m!s6$IQ4J!s6%l!s6$KQ4!#NK$4k!s6$NQ4O!s6%gQ33Q4PQ4Q!#;'&!tX$34!tX/fQ35!tX+vO6Q4eQ35!tX,wO6Q4d!s9$!tX,c!s6$!tX,b!s6$!tX,a!s6$!tX,SQ38!tX/^!tX&9!tX-!zr+!#6dLO!#6d%xO2S4y!#3A%z!#3A,z!#3A,{!#5E%|O2S4}!~=${!#5E%~O2S50!#3J250O1S51O1S52!#3J&53!sl%54O2S55Q1WQ53!sl%56O2S57!#3V%52!#3V$58!sW&9O2S5:!sA$8!sW&;O2S5<!#3_%5<!#6d&5=O2S5>O1S5?!z|'!#6SZxO2S5@!v8%5A!v8,5A!v8,5!#PL-5!#PL'5C!v/4CO1S5DO1S5E!v/+F!sc/F!#6S05E!u{&G!sK/G!t0+H!ur'H!#6S15I!#6S7!s=%qO3S5J!}i-5K!yS,5<O1S5LQ!s:0:O1S5M!s:17O1S5N!s:15O1S5O!s:1!xs$P!s:04}O1S5Q!s:/f5O1!s6-sQ!x-%R!#4+/4iQ!u-1S!sV-!u-$TQ!s:0!u-$U!s:1!u-$V!s:1!u-$W!s:1!u-$X!s:0!u-%Y!s:/!u-%!s6+qQ4qQ!#4n'5>!wT&Z!#4n$!s6&O6Q5Y!#4n%|O2S5[O6Q5XQ30Q4}Q!|[%\O6Q5WQ30Q50Q54!s[%V!s6$5Q56!s6%U!s6$7Q59!s6%T!s6$:Q5;!s6%RQ33Q5<Q5=!#4n&!tX$34!tX/Q!#4n%!tX$]O6Q5PQ35!tX,^O6Q5OQ35!tX/N!s6$!tX,M!s6$!tX,L!s6$!tX,?Q38!tX/^!tX&9!tX,i211bn0112101!#v|$pB2121!s:K!#tnX25!#kq,5!~3-!#Uh-5!#Uh'5!#Uh35`O1S5aO1S5!#Uh'5!#Uh-5!#Uh15!#Uh%5!#Uh-5!#Uh'5!#Uh&5!#Uh25fO!#rl9!s@%!#l335f!#HVN!#rg&2!#5=,2!#5=-g!#70%hO2S5i!u+$g!#70%jO2S5k!v94kO1S5lO1S5m!v9+n!sl&oO2S5p!sl$n!sl&!u[$r!vE'm!vE&s!sW&tO2S5u!sA$s!sW&vO2S5w!vN'w!#8O'xO2S5yO1S5!#?G$\Q!#r5Q2X!uz-X!uz-{!wz/{!wz+|!uq4|O1S5}O1S5~!uq'6!#}h-60!y+2~!ue%61!sK/1!t0'62!u\&62!y+263!xj8!s=%qO3S64O!#61+65!#7A,wO1S66Q!s:0uO1S67!s:1rO1S68!s:1pO1S69!s:1kO1S6:!s:1iO1S6;!s:/f3O1!s6-sQ!wp$6<!wp'!#Xm$lQ!u-1=!sV-!u-$>Q!s:0!u-$?!s:1!u-$@!s:1!u-$A!s:1!u-$B!s:1!u-$C!s:/!u-%!s6+qQ2vQ!#o1'5y!wT&D!#89%y!#6_&6CQ30f3Q!|E$6EO6Q6BQ30Q5iQ!|E$6FO6Q6A!s9$kQ5o!s[%@!s6$pQ5!sk&?!s6$rQ5t!s6%>!s6$uQ5v!s6%<Q33Q5wQ5x!#89&!tX$34!tX/;Q35!tX+GO6Q6:Q35!tX,HO6Q69!s9$!tX,8!s6$!tX,7!s6$!tX,6!s6$!tX+5zQ38!tX/^!tX&9!tX-!#nfW3;!#f:,;!}J,6I!|@/I!|@+J!}J36JO1S6KO1S6L!}J+M!sc/M!}J16L!}J&N!sK/N!t0+O!}J'O!}J3PO!#m59!s@%!#fT3!s=%!#m5R3F!v0-F!v0-Q!#61$6RO2S6S!u+$Q!#61$6TO2S6U!v94UO1S6VO1S6W!v9+X!sl&!s^$Z!sl$X!sl&[O2S6\!vE'W!vE&]!sW&^O2S6_!sA$]!sW&`O2S6a!vN'a!#7P&6bO2S6cO1S6d!~^&!#lVQ3]!uz-]!uz-e!wz/e!wz+f!uq4fO1S6gO1S6h!uq+i!sc/i!y+2h!ue&j!sK/j!t0+k!u\'k!y+3l!xj9l!#7P'mO!#5H,n!xt,6aO1S6oQ!s:0_O1S6p!s:1\O1S6q!s:1ZO1S6r!s:1!x]$s!s:1SO1S6t!s:/f4O1!s6-sQ!wp%u!wp'!#U:$qQ!u-1v!sV-!u-$wQ!s:0!u-$x!s:1!u-$y!s:1!u-$z!s:1!u-${!s:1!u-$|!s:/!u-%!s6+qQ3zQ!#jX'6c!wT&}!#7P$!s6&O6Q6|!#jX$!|E%~O6Q6{Q30Q6SQ!|E$70O6Q6z!s9$UQ6Y!s[%y!s6$ZQ6[!s6%x!s6$\Q6^!s6%w!s6$_Q6`!s6%uQ33Q6aQ6b!#7P'}!#7P$!tX-t!#jX$!tX$71O6Q6sQ35!tX,!sK$r!s9$!tX,q!s6$!tX,p!s6$!tX,o!s6$!tX,dQ38!tX/^!tX&9!tX-!#jXW43!#VA,3!}J,73!|@-73!|@'74!}J374O1S75O1S76!}J'7!$<M-77!}J176!}J%78!sK/8!t0+9!}J&79!}J27:O!#iR9!s@%!#SI3!s=%!#iRR4>!v0->!v0-!$>5$S7<O2S7=!u+$!$>;$S7>O2S7?!v94?O1S7@O1S7A!v9+!#W#$S7CO2S7D!sl$!#W,$S7EO2S7F!vE'A!vE&!#ib%7HO2S7I!sA$!#ib%7JO2S7K!vN'K!#7P&7LO2S7MO1S7N!~^&!#YKQ4U!uz-U!uz-O!wz/O!wz+P!uq4PO1S7QO1S7R!uq+S!sc/S!y+2R!ue&T!sK/T!t0+U!u\'U!y+3V!xj9V!#7P&7WO!#5H+7X!xt,7KO1S7YQ!s:0IO1S7Z!s:1FO1S7[!s:1DO1S7\!s:1!x]$]!s:1=O1S7^!s:/f5O1!s6-sQ!wp%_!wp'!#Y5&!u-1!#i:,!u-%aQ!s:0!u-$b!s:1!u-$c!s:1!u-$d!s:1!u-$e!s:1!u-$f!s:/!u-%!s6+!#Y507M!wT&g!#7P$!s6&O6Q7f!#Y5$!|E%hO6Q7eQ30Q7=Q!|E%iO6Q7d!s9$?Q7C!s[%c!s6$DQ7E!s6%b!s6$FQ7!#ek$7a!s6$IQ7!#ek$7_Q33Q7KQ7L!#7P&!tX$34!tX/^!#Y5$!tX%jO6Q7]Q35!tX,kO6Q7\!s9$!tX,[!s6$!tX,Z!s6$!tX,Y!s6$!tX,NQ38!tX/^!tX&9!tX-!y5+!#47@!$QF,4!$QF,7l!~p&mO2S7n!|7$l!~p&oO2S7p!}D4pO1S7qO1S7r!}D+!#TZ%7tO2S7u!sl$!#TZ%7vO2S7w!}P'r!}P&x!sW&yO2S7z!sA$x!sW&{O2S7|!}Y'|!#47'}O2S7~O1S80!{E'!#47P5@!#fF,@!uz,8!#T%-8!#T%'82!uq382O1S83O1S84!uq'8!#}N-85!#47084!ue%86!sK/6!t0+7!u\&87!#47188!#477!s=%qO3S89!~/-8:!#3',|O1S8;Q!s:0zO1S8<!s:1wO1S8=!s:1uO1S8>!s:1pO1S8?!s:1nO1S8@!s:/!~/$!s6,sQ!wp%A!wp'!#47&!u-1B!sV-!u-$CQ!s:0!u-$D!s:1!u-$E!s:1!u-$F!s:1!u-$G!s:1!u-$H!s:/!u-%!s6+!#471~!wT&I!#47%~!}''8H!#47%mO2S8JO6Q8GQ30Q7nQ!|E$8KO6Q8F!s9$pQ7!#S9$8E!s6$uQ7!#S9$8D!s6$wQ7y!s6%C!s6$zQ7{!s6%AQ33Q7|Q7}!#47&!tX$34!tX/@!#47%!tX$LO6Q8?Q35!tX,MO6Q8>!s9$!tX,=!s6$!tX,<!s6$!tX,;!s6$!tX,0Q38!tX/^!tX&9!tX,!#fA^!#fU8!$bB={!|G$|!|B1NO!$]^9!s@%!$]^3!s=%!$]^G28Q1oQ29!t?1OO!#en9!s@%!#`&3!s=%!#Dr82G!t0$H!#5C$8PO2S8QO1S8!#oq&!#cP72[!s\$\!tf1S!tL9S!#3C'T!};/U!tV&2hQ!s2,i!s2,!#`H%!s6,sQ!th%!$XZ&!#`H'!s~1W!sr'rQ!s2,s!s2,!#_@%!s6,!#_@08Q!uD&X!}3%!s6&O6Q2sQ!$O7'!z\$VQ33Q2GQ8P!|6+X!|6%!s[-iQ!$N''7O6Q8RQ38!s[/^!s[&9!s[-!#]F=3>Q1oQ3?!w@1YO!#[F9!s@%!#UZ3!s=%!y$93L!t0$M!y$&ZO2S8[O1S8\!w>&!#Y$73`!s\$a!tf1]!tL9]!y$+^!x$/_!tV&3mQ!s2,n!s2,!#Ux%!s6,sQ!th%`!th'!#Ux&!s~1a!sr'wQ!s2,x!s2,!#Tp%!s6,!#Tp08[!uD&b!y$&[!wn'3xQ!$@@'~O6Q8`Q33Q3LQ8Z!y$+b!y$&!s[,nQ!$?C&41O6Q8\Q38!s[/^!s[&9!s[-!#Rv=46Q1oQ47!w@1cO!#Pv9!s@%!#=y4c!y$=4D!t0$E!y$&dO2S8eO1S8f!w>&!#AG74X!s\$Y!tf1g!tL9g!y$+h!x$/i!tV&4eQ!s2,f!s2,!#>?&i!y$-!th$!$_@&!#>?+!s~0k!sr'oQ!s2,p!s2,!#=7&!s6+!#=708e!uD&l!y$&e!wn'4pQ!$2=&4uO6Q8jQ33Q4DQ8d!y$+l!y$&!s[,fQ!$1@&4wO6Q8fQ38!s[/^!s[&9!s[-!wg/50Q1oQ5!#F0%8mO2S8nO1S8o!wg?5C!s\$D!wg1p!wg9p!wg+q!vg/!$J~&5PQ!s2,Q!s2,!wg'!$Kr,!th%s!wg4!s~0t!sr'XQ!s2,Y!s2,!wg't!wg:n!uD&u!wg&n!vU'5YQ!$%6&5\O6Q8sQ33Q50Q8m!wg+u!wg&!s[,QQ!$$9&5^O6Q8oQ38!s[/^!s[&9!s[,!$#Az5`!w|$!#6g1vO!#>Q:v!#='8v!~M=5k!t0$l!yd&wO2S8xO1S8y!wz&!#>Q75|!s\$}!tf1z!tL9z!yd+{!xd/|!tV&6:Q!s2,;!s2,!#>Q&|!yd-!th$}!th'!#>Q'!s~0~!sr'BQ!s2,C!s2,!#>Q&!s6+!#>Q1x!uD%90!yd&x!y/'6CQ!#va&6FO6Q8}!yd$kQ8w!yd'!s[$34!s[/;Q!#ud&6HO6Q8y!yd$!s[,^!s[&9!s[-!#>Q=6JQ1oQ6K!w@091O!#>Q9!s@%!#='3!s=%!y$96U!t0$V!y$%92O2S93O1S94!w>&!#>Q76f!s\$g!tf15!tL95!y$'96!x$-97!wt'sQ!s2,t!s2,!#>Q%!s6,sQ!th%8!th'!#>Q&!s~19!sr'{Q!s2,|!s2,!#>Q%!s6,!#>Q093!uD&:!y$%!s6&O6Q6|Q!#l9&70O6Q98Q33Q6UQ92!y$+:!y$%!s[-tQ!#k<&72O6Q94Q38!s[/^!s[&9!s[-!#>Q=74Q1oQ75!w@1;O!#>Q9!s@%!#8B3!s=%!y$97?!t0$@!y$&<O2S9=O1S9>!w>&!#9h77P!s\$Q!tf1?!tL9?!y$+@!x$/A!tV&7]Q!s2,^!s2,!#9h%!s6,sQ!th%B!th'!#9h&!s~1C!sr'eQ!s2,f!s2,!#9h%!s6,!#9h09=!uD&!$&o%!s6&!#as$!#ai&7iO6Q9BQ33Q7?Q9<!y$+!$%r%!s[-^Q!#`l&7kO6Q9>Q38!s[/^!s[&9!s[-!wg0p!w1$q!wg&EO2S9FO1S9G!wg?82Q1oQ83!wg1H!wg9H!wg+I!vg/J!tV&8?Q!s2,@!s2,!wg'J!wg-!th$K!wg4!s~0L!sr'GQ!s2,H!s2,!wg'L!wg:F!uD&M!wg&F!vU'8HQ!#YA&8KO6Q9K!wg$pQ9E!wg+M!wg&!s[,@Q!#XD&8MO6Q9G!wg$!s[,^!s[&9!s[,!#WQr!#>y8!~l417Q10Q1[!#b~0Z!#bD21ZO1O1S9!$pX'9!#p7-9O!#bA09!$pL%9P!sK/P!sK+Z!%9O19QQ!#bR$9QO!#bR09R!#4F$0!#4F4!s@$s!s@'!z7+R!#4F,e!ug/g004kS9S!sX$!s{;!sD+!t#5!sA+!t''i221s!z?$2o").
Qed.

Lemma ss_proj : forall s v, ds_pending (set_status s v) = ds_pending s /\ ds_pending_out (set_status s v) = ds_pending_out s
  /\ ds_bi_valid (set_status s v) = ds_bi_valid s /\ ds_pending_buf_size (set_status s v) = ds_pending_buf_size s
  /\ arr_len (ds_pending_buf (set_status s v)) = arr_len (ds_pending_buf s) /\ ds_strm (set_status s v) = ds_strm s
  /\ ds_status (set_status s v) = v.
Proof. intros [] v; repeat split; reflexivity. Qed.

Lemma fp_status : forall s, ds_status (flush_pending s) = ds_status s.
Proof. ltac2:(KReplay.run1z (kr_t_ZdDeqDeflateU ()) [] "##gpp%1p%2p%3p'2g0000S10g007IS11g006KS12g0031S13g00QTS14g01V[S15g00Y9S16Q12Q10Q11g01HBS17f0O1g00L`S18g00M>S19Q!s%'g00<>S1:O1O1O1S1;!s,%<O2g01X9S1=g01YWS1>g01[3S1?g01\PS1@Q1?Q1@f0g01^1S1AQ13g01_DS1B!t@&7fS1C!s2%1`dS1Dg00ZRS1Eg01b5S1Ff0O1Q!tc$SKS1GQ!s%6!tg&!s$,S1HO2O1O4O2S1Ig00H8S1JQ1CQ1I!st$!sZ%2O2S1KQ!te$Q1BQ1KO1!sK$!s-$Dg00W?S1Lg01cPS1MQ!t[%!sg&;O1S1N!t5,OQ!t0&O!t01g009BS1PO2Q!s'%2Q!wv$N@S1QQ1NQ!wC%O2Q1=Q1>!vP'!td+!uv%!vA$Q1D!tR+!tC%R!tC'R!uM3SQ1LQ1FQ1SO1Q!tv$2S1Tg00JhS1UQ17Q1T!s@+f0n010!s#$2010!s411S1VO1S1WO1S1Xg00UmS1Y!tD$V!w3%ZO2Q1XQ1Z!s^3[!ui$S1\!ul$2g00?7S1]!xt%KDS1^!v,%f0!zO+Q17f2O1Q1<O2S1_!v3/!v9&2!v9,!sO$C!s,%DQ1EQ1F!s3%!xm-`!vA'`!vA3a!xh-a!xh&a!sq&LQ!x^%2!x^%!xV-b!sv'b!sv1Q!xQ2Q!xL+2O1O2S1c!xO0!u<=!tC&!t<%d!t<'d!u43e!xO'e!xO-fQ!xJ&f!xJ,2!xJAg!wA-CQ1?g00CgS1hg01dbS1iQ1gQ1Jg01fCS1jQ1gO1S1k!s[$3Q14Q15Q16!s=&lO1S1mQ!y4&g!y4%nO2Q1mQ1n!tH3o!|,%1gcS1pg01iCS1qg01jcS1rQ1lg01l<S1s!wj'gO1Q1kQ1o!v9%tg01mQS1u!tm%ncS1vQ1tO1Q!t$$!w:$w!v-$5Q1w!s='!vE$x!s=$CQ1x!s=+S1yO1!x,&iQ1y!s1&y!u'1!s41O1Q1^!wt$3f!zz'!s;$!zz$z!{[%Q!{V$Q!{Q/!{943!x{,3!x{%3O!{9-!s3$!{9-{!y''{!y'3|!{9-|!sp$!s-&!{9-3!{94}!sv'}O!{9:S1~!{<33!w$$2!uE0!u?>!tF&!t?$21!t?&21!u7222!{<&22!tr'2S23!{<&23!s;+f3!{<1S24!wb73!wb%g00_CS25!wO%!}G%Q1c!wgFf4!uH,4!uH%4!uH+4!uH,6!uH'6!uH37!uH'7!uH-8!uH'8!s;-9f!u:10!u:%4!yv&!u5+!w@&:Q2:i201bn0112001020000pB2120!s:01!s:%!~A+Q1h!{K$!x?%z!zO61!ul,!vh$C!s,%!zO'!s3$!zO,2;!ut';!ut3<!zO,2<!sp$!s-&!zO-1!zO32=!sv'=O!#6bI1!#<03!u9=!t@&!t9%>!t9'>!u13?!x#'?!wj-@!x#'@!s;+f1!#6_?2A!t0$jQ2AO1S2B!#682!s=%CO1S2D!#68%2AO1O1S2EO2Q2DQ2E!sy3F!v'%pQ1qQ1rQ2CQ!#5|'2AO1Q2BQ2F!uV%GQ1u!tO$vQ2GO1Q!sb$!yV$H!#5r%2H!s='!uX$I!#5r%2I!s=,1!w:,!|=7i!yj41!#3$%Q1<O2Q1~Q!}U3S2J!v5'JO1S2K!v54!s=$LO1S2M!v5'J!v5%NO2Q2MQ2N!sy3O!v52L!v5-JO1Q2KQ2O!v5%P!v5-PO1Q!sb$!v5$Q!v5'Q!s='!v5$R!v5'R!s=+S2S!v6%2S!#4&=Q1_!vW4!vO3!#8c7!#4$<E!#4'%!}:0T!{/'T!{/3U!}:-U!}:&U!}:24!}:4V!sv'V!}:K4!}:$!#4u4!wm3W!xh'WO1S2X!xh4!s=$YO1S2Z!xh'W!xh%[O2Q2ZQ2[!sy3\!xh2Y!xh-WO1Q2XQ2\!uN%]!xh-]O1Q!sb$!xh$^!xh'^!s='!v]$_!xh'_!s=+S2`!ux$O!#7G/!#AC+~!vl%!#A=$!s3$O2S2a!xv@!xn45!xn,5!xn%5!xn/5!xn2!#En&2!#En1S2c!xn-c!xn&c!xn25!xn4!#EP&2d!xn;S2e!x8'eO1S2f!x8%f0!x7'!s<$g!v$+2eO1O!#Ay1S2h!x%2g!x%-eO1Q2fQ2h!ta%i!x%-iO1Q!sb$!vy$j!x%'j!s='!up$k!x%'k!s=+S2l!x%-5!#<J2!{&$S2mQ2m!#<E6Q20!~'R!x5>!w<&!uR%n!w5'n!x,3o!#9~&oO!#9~+p!#9~&p!s;+f5!#AI2q!we'qO1S2r!|w4!s=$sO1S2t!wi'q!|w%uO2Q2tQ2u!wt3v!wt2s!wt-qO1Q2rQ2v!uH%w!wt-wO1Q!sb$!v|$x!wt'x!s='!uJ$y!wt'y!s=+S2z!wt6!u8,9!|w-!s3%O2S2{!|wJf6!wb,6!wb%6!wb+6!wb,|!wb'|!wb3}!wb'}!wb-~!wb'~!s;,30!wR&30O1S31!|92!s<%2!uB+30!|9633!wC132!wC,30O1Q31Q33!u%$34!wC,34O!s>$!wC%35!wC&35!s='!tn$6!wC&36!s=+S37!wC-6!|935!sv%8Q38!|98!wl'!#9R&Y!#:a%!s]%9!wj>f!#Gt$j!wT%!vG/!w\%!sr&6!vB2000S3:!vB1!sY%!vF+!s3%!t#%3:!vI%;!vI-;!s>%!vI&<!vI'<!s='!v4$=!vI'=!s=+S3>!vI6!v:<!s:-1!#Hl&!s:7!#>z52`O!#J40!#9L32l!|<1!#4{N2z!sb2!|Y437!uZJQ!xQ53>!v>r!vfM!#F2/Q1\Q1V!s2'!#M'1!#A-$jQ1VO1S3?Q1[!yh2W!}+,1VO1Q!sJ%!ya$@!ya-@O1!sb%!ya$A!ya'A!s='!yL$B!ya'B!s=+S3CO!#W/+3C!s1%3C!~k1!#EG60O1O3e!ub+g003O!#c7&!sD'i211spB0121o").
Qed.

(** r16: the status (and gzindex) through the front's early returns and the trailer *)
Lemma st_slf : forall s v, ds_status (set_last_flush s v) = ds_status s. Proof. intros [] v; reflexivity. Qed.
Lemma st_strm : forall s v, ds_status (set_strm s v) = ds_status s. Proof. intros [] v; reflexivity. Qed.
Lemma gz_strm : forall s v, ds_gzindex (set_strm s v) = ds_gzindex s. Proof. intros [] v; reflexivity. Qed.
Lemma st_wrap : forall s v, ds_status (set_wrap s v) = ds_status s. Proof. intros [] v; reflexivity. Qed.
Lemma st_pb : forall s c, ds_status (put_byte s c) = ds_status s. Proof. intros [] c; reflexivity. Qed.
Lemma st_puts : forall cs s, ds_status (puts s cs) = ds_status s.
Proof. induction cs as [|c r IH]; intros s; [reflexivity|]. cbn [puts]. rewrite IH. apply st_pb. Qed.

Lemma f1_ret_keep : forall s f a c, f1_spec s f = Some (a, c) -> ds_status a = ds_status s /\ ds_gzindex a = ds_gzindex s.
Proof.
  intros s f a c. unfold f1_spec, err_return. ifs; cbv beta iota; intros E; try discriminate; injection E as <- _;
    split; first [reflexivity | apply st_strm | apply gz_strm].
Qed.
Lemma f2_ret_status : forall s f a c, f2_spec s f = F2Ret a c -> ds_status a = ds_status s.
Proof.
  intros s f a c. unfold f2_spec, err_return. cbv zeta. ifs; cbv beta iota; intros E; try discriminate; injection E; intros _ <-;
    repeat first [rewrite st_slf | rewrite fp_status | rewrite st_strm]; reflexivity.
Qed.

Lemma f3g_busy : forall gzh s, ds_status s = BUSY_STATE -> f3g_spec gzh s = (s, None).
Proof. intros gzh s S. apply f3g_other; rewrite S; sne. Qed.

Lemma f3g_init0 : forall gzh s, ds_status s = INIT_STATE -> ds_wrap s = 0 ->
  f3g_spec gzh s = (set_status s BUSY_STATE, None).
Proof.
  intros gzh s S W. unfold f3g_spec. cbv zeta. rewrite S, W, Z.eqb_refl. cbn [andb Z.eqb]. cbv beta iota.
  rewrite pj_status_status. change (BUSY_STATE =? INIT_STATE) with false. change (BUSY_STATE =? GZIP_STATE) with false.
  cbv beta iota. apply from_extra_busy. reflexivity.
Qed.

Lemma f3g_zlib : forall gzh s, ds_status s = INIT_STATE -> ds_wrap s <> 0 -> f3g_spec gzh s = deflate_zlib_header s.
Proof.
  intros gzh s S W.
  assert (ZS : ds_status (fst (deflate_zlib_header s)) = BUSY_STATE).
  { rewrite deflate_zlib_header_spec. cbv zeta. pose proof (zs3_keep s) as (_ & _ & Zs).
    destruct (negb (ds_pending (flush_pending (zlib_s3_spec s)) =? 0)); cbn [fst];
      rewrite ?pj_status_last_flush, fp_status; exact Zs. }
  unfold f3g_spec. cbv zeta. rewrite S, (proj2 (Z.eqb_neq (ds_wrap s) 0) W), Z.eqb_refl. cbn [andb]. cbv beta iota.
  rewrite S, Z.eqb_refl. cbv beta iota.
  destruct (deflate_zlib_header s) as [t [rc|]]; cbv beta iota; [reflexivity|].
  cbn [fst] in ZS. rewrite ZS. change (BUSY_STATE =? GZIP_STATE) with false. cbv beta iota. apply from_extra_busy. exact ZS.
Qed.

Lemma f3g_gzip : forall gzh s, ds_status s = GZIP_STATE -> f3g_spec gzh s = hdr_g gzh s.
Proof.
  intros gzh s S. unfold f3g_spec, hdr_g, from_extra, from_name, from_comment. cbv zeta.
  assert (I0 : (ds_status s =? INIT_STATE) = false) by (rewrite S; reflexivity).
  assert (G0 : (ds_status s =? GZIP_STATE) = true) by (rewrite S; reflexivity).
  rewrite I0. cbv beta iota delta [andb]. rewrite I0, G0. cbv beta iota. reflexivity.
Qed.

(** past INIT_STATE the header pass is S6.1's hdr_g: from GZIP_STATE, or from the header state an earlier call
    returned in (EXTRA / NAME / COMMENT / HCRC), or a no-op at BUSY_STATE *)
Lemma f3g_hdr : forall gzh s, ds_status s <> INIT_STATE -> f3g_spec gzh s = hdr_g gzh s.
Proof.
  intros gzh s I. destruct (Z.eqb_spec (ds_status s) GZIP_STATE) as [G | G]; [exact (f3g_gzip gzh s G)|].
  unfold f3g_spec, hdr_g, from_extra, from_name, from_comment. cbv zeta.
  assert (I0 : (ds_status s =? INIT_STATE) = false) by (apply Z.eqb_neq; exact I).
  assert (G0 : (ds_status s =? GZIP_STATE) = false) by (apply Z.eqb_neq; exact G).
  rewrite I0. cbv beta iota delta [andb]. rewrite I0, G0. cbv beta iota. reflexivity.
Qed.

Lemma f3g_twin : forall gzh hb a1 a2, DRELh hb a1 a2 -> GZE a1 a2 -> gzp gzh a1 ->
  ds_pending a1 = 0 -> ds_pending_out a1 = 0 -> 0 <= ds_bi_valid a1 <= 16
  -> ds_pending_buf_size a1 = arr_len (ds_pending_buf a1) -> 16 <= ds_pending_buf_size a1
  -> ds_pending_buf_size a1 + 4 < 2 ^ 32 -> 0 <= cs_avail_out (ds_strm a1)
  -> (ds_status a1 <> BUSY_STATE -> ds_bi_valid a1 < 8)
  -> RefDeflateEnd1.dstatus_ok (ds_status a1) -> ds_status a1 <> FINISH_STATE
  -> F3R hb (f3g_spec gzh a1) (f3g_spec gzh a2).
Proof.
  intros gzh hb a1 a2 DR GE GP P0 PO0 Hb Lz Lz16 Lzw Lo Hbi DS NF.
  pose proof (dr_ctl _ _ _ DR) as (Es & Ep & Epo & Elf & Eb & Em & Ew & El & Est & Ez & Eh).
  destruct (Z.eqb_spec (ds_status a1) INIT_STATE) as [S | SI];
    [| destruct (Z.eqb_spec (ds_status a1) BUSY_STATE) as [S | SB0]].
  - (* INIT_STATE *)
    pose proof (Hbi ltac:(rewrite S; sne)) as Hb8.
    destruct (Z.eqb_spec (ds_wrap a1) 0) as [W0 | W0].
    + rewrite (f3g_init0 gzh a1 S W0), (f3g_init0 gzh a2 ltac:(congruence) ltac:(congruence)). cbn [F3R].
      split; [apply set_status_relh; exact DR|]. unfold FO.
      pose proof (ss_proj a1 BUSY_STATE) as (X1 & X2 & X3 & X4 & X5 & X6 & X7).
      rewrite X1, X2, X3, X4, X5, X6, X7. repeat split; try lia; left; reflexivity.
    + rewrite (f3g_zlib gzh a1 S W0), (f3g_zlib gzh a2 ltac:(congruence) ltac:(congruence)).
      rewrite !deflate_zlib_header_spec. cbv zeta.
      destruct (zlib_s3_rel hb a1 a2 DR P0 PO0 ltac:(lia)) as (DZ & Zp & Zpo & Zlen & Zo & _).
      pose proof (zs3_keep a1) as (Zb & Zz & Zs).
      set (z1 := zlib_s3_spec a1) in *. set (z2 := zlib_s3_spec a2) in *. clearbody z1 z2.
      assert (DF : DRELh hb (flush_pending z1) (flush_pending z2)).
      { apply flush_pending_relG; [exact DZ | lia | lia | lia | rewrite Zpo, Zlen, <- Lz; lia | lia
                                   | unfold POB; rewrite Zpo; intros C; contradiction]. }
      pose proof (dr_ctl _ _ _ DF) as (_ & Ep3 & _).
      pose proof (flush_pending_counts z1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
      pose proof (fp_keep z1) as (_ & Kz & _). pose proof (fp_len z1) as Kl. pose proof (fp_status z1) as Ks.
      pose proof (fp_po0 z1 ltac:(lia) ltac:(lia) ltac:(intros; exact Zpo)) as PZ.
      rewrite Ep3.
      destruct (Z.eqb_spec (ds_pending (flush_pending z1)) 0) as [F0 | F0]; cbn [negb]; cbv beta iota; cbn [F3R].
      * split; [exact DF|]. pose proof (PZ F0). unfold FO. cbv zeta in Q2. repeat split; try lia; try (left; congruence).
      * split; [reflexivity|]. split; [apply set_last_flush_relh; exact DF|].
        pose proof (slf_proj (flush_pending z1) (-1)) as (Up & Upo & _). rewrite Up, Upo. split; [exact PZ|].
        apply gze_of_busy. left. rewrite st_slf, Ks. exact Zs.
  - (* BUSY_STATE: no header *)
    rewrite (f3g_busy gzh a1 S), (f3g_busy gzh a2 ltac:(congruence)). cbn [F3R].
    split; [exact DR|]. unfold FO. repeat split; try lia; try (left; exact S).
  - (* GZIP_STATE (S6.1) or a header state an earlier call returned in: the rest of hdr_g *)
    rewrite (f3g_hdr gzh a1 SI), (f3g_hdr gzh a2 ltac:(congruence)).
    assert (GH : GHR a1) by (unfold GHR; specialize (Hbi SB0); repeat split; lia).
    pose proof (hdr_g_rel gzh hb a1 a2 DR GE GH PO0 (fun _ => P0)) as (Er & DRr & GEr & GHr & SFr & POr).
    assert (AC : acc a1) by (unfold acc; repeat split; lia).
    pose proof (f3g_acc gzh a1) as FA. rewrite (f3g_hdr gzh a1 SI) in FA.
    destruct (hdr_g gzh a1) as [b1 [c1|]]; destruct (hdr_g gzh a2) as [b2 [c2|]]; cbn [fst snd F3R] in *;
      try discriminate.
    + injection Er as ->. destruct GHr as (_ & _ & _ & _ & _ & _ & _ & GP0). split; [reflexivity|]. split; [assumption|].
      split; [assumption | exact GEr].
    + destruct (FA b1 AC P0 GP DS NF eq_refl) as (_ & SB & _ & PB).
      destruct GHr as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
      split; [exact DRr|]. unfold FO. repeat split; try lia; try (left; exact SB).
Qed.

(* ===================================================================== *)
(** ** The front twin *)
(* ===================================================================== *)

Definition FR (hb : Z) (o1 o2 : front_out) : Prop :=
  match o1, o2 with
  | FrontRet a1 c1, FrontRet a2 c2 => c2 = c1 /\ DRELh hb a1 a2 /\ (ds_pending a1 = 0 -> ds_pending_out a1 = 0) /\ GZE a1 a2
  | FrontBlocks a1, FrontBlocks a2 => DRELh hb a1 a2 /\ FO a1
  | FrontIdle a1, FrontIdle a2 => DRELh hb a1 a2 /\ FO a1
  | _, _ => False
  end.

Lemma boi_twin : forall hb a1 a2 f, DRELh hb a1 a2 -> FO a1 -> FR hb (blocks_or_idle a1 f) (blocks_or_idle a2 f).
Proof.
  intros hb a1 a2 f DR F. pose proof (dr_ctl _ _ _ DR) as (Es & _ & _ & _ & _ & Em & _ & El & _).
  assert (BC : blocks_cond a2 f = blocks_cond a1 f) by (unfold blocks_cond; rewrite Es, Em, El; reflexivity).
  unfold blocks_or_idle. rewrite BC.
  destruct (blocks_cond a1 f); [cbn [FR]; exact (conj DR F)|].
  destruct (f =? Z_NO_FLUSH); cbn [FR]; [| exact (conj DR F)].
  destruct F as (_ & Fpo & _ & _ & _ & _ & Fs). split; [reflexivity|]. split; [exact DR|].
  split; [intros; exact Fpo | apply gze_of_busy; exact Fs].
Qed.

(** f2 (the last-flush update, the pending flush, its error returns) keeps gzindex, on either twin *)
Lemma f2_gzindex : forall s f, ds_gzindex (f2_st (f2_spec s f)) = ds_gzindex s.
Proof.
  intros s f.
  assert (L : forall t v, ds_gzindex (set_last_flush t v) = ds_gzindex t) by (intros [] v; reflexivity).
  assert (M : forall t c, ds_gzindex (set_strm t c) = ds_gzindex t) by (intros [] c; reflexivity).
  unfold f2_spec, err_return. cbv zeta. ifs; cbv beta iota; cbn [f2_st];
    rewrite ?M, ?L, ?flush_pending_gzindex, ?L; reflexivity.
Qed.

(** the twins agree on gzindex where the header pass reads it, and the first twin's gzindex is in range there ([gzp]):
    from the call's caller, since DRELh does not relate gzindex *)
Theorem front_twin : forall gzh hb s1 s2 f, DRELh hb s1 s2 -> GZE s1 s2 -> gzp gzh s1 -> LF s1 ->
  FR hb (front_spec_g gzh s1 f) (front_spec_g gzh s2 f).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqDeflateU ()) [] "#,O~p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g00jOg0031S10g0000S11Q11Q10g020AS12f3f2f1O3g021VS13f3f2O2g022kS14f6f4!s4$45S15f5O1g025@f7f6f5f4f3O5g002OS16g001oS17!t,%O2S18p-0g026PS19!so%Q!sE'p-0f0Q16Q!sK$Q19f8f7O2S1:!sI1g01GgS1;g00?7S1<Q10f0f3O3S1=Q12f=f4f1O3O2i202p0i212a2i222c2n2001120000120121122g027kS1>i231xn101123000210!sO$i241pi252a1i262c1!sj&4!sj'5126!u+05!uL%>g028HS1?!sz2400!s85f1Q15f7O1Q1;g028dS1@g009BS1Ag01fCS1Bf8O1O2Q1;Q1@Q1Ag007fS1C!s=/g00H8S1DQ!sT%Q!sD'S1Eg01I_S1F!sU-<Q10Q!s8%g029@S1G!xs$1_DS1H!sO%O3!t$+L`S1Ig00M>S1JQ!s%'g00<>S1KO1O1S1LO1S1MO1S1NO1S1OQ!t?-g02:SS1PQ1D!s=&Q1IQ!sY%Q!yg$:o!s8$JQ!su'R!s6'!st$SO1S1TO2S1U!u8&!v%+1HBS1V!t9'@Q!s2%Q1OO2!tJ';LS1W!sB$Dg02;fS1X!t+$!t|$YQ1EO2Q!si,XQ1Y!u3+O2Q1P!sz+Y!sz,<CS1Z!vg'!w9&AO3O1!sV&9!sV&S1[pB1000!w>-C!sU+!sg,9!s8&!sS-!uV&V[S1\g00Y9S1]!td$!tu$W!sb%g01KDS1^!x9&<\S1_O3!sE+Q!s@+>8S1`!s@71?dS1a!sZ8?TS1b!s@8A0S1c!u6,!s='BOS1dO3O2!s$'Q!uu'!s9,!s$,g02CkS1ef:!|T%g02E6S1fQ19f9f7!#3#,Q1ff0g02FUS1gf1f0O2S1hi272s'i282rc!}R37128S1ig02H4S1jQ1fg02IPS1k!t%'h!t+'6Q10O1!sH%JkS1lf<f0O2!s?%!tH$Q1gf2!tC%mg02L:S1nf1f:O2i291o!~3%9!~3'800i2:3s''!tc&3!tc':129S1oQ1nf0f8O2S1pn!sG'3!u+'1!s-$0127!#334!vF%Q1fQ1:Q1iQ!uO$Q1k!#6-$!uJ$oQ!s{SO3f0!z+%Q1Bf:!#3q/Q1Cf;!s8/DQ1Bf;!#3g$!s?$S1qQ1F!sK-!#3b&!sK$G!s3$H!sE%!#3X&Q!~|%!sY,!~w'!sY$QO2Q!~E3Q1V!sU'@!s2&!~@,Q!~;'!}r'qO2!sW-!~-';!~-0;!~-/Q!~%/;!~%3<!~%+r!~%6;!~%4<!s8&S1s!sV%S1t!u@-\Q1]!t[$!}}/Q1^!sp%!}s3!s;$`!s;7a!s;7b!s;7!}_0!s8$!}Z2r!}Z=!xx0<!xx4!ub$!s?&S1uQ1F!sK-!xx'<!xx/<!xx6<!xx4<!xx?<!xx-<!xx@u!xx%<!xx1<!xx'r!xl,s!x]+=!x]+v!x]6<!x]4=O!#7`-S1w!xZ3<!xZ6<!xZ7<!xZ7<!xZ7<!xZ7<!xZ4<!xZ6v!xZ;Q1ef>!#3g,9f=f;O2!#3m/!s8&!#694Q1lf@!#643mQ1nf1f>O2!#5y4!#5r8x!#5r$<O2S1y!#5r[9f<!u14<!u1+xQ!t%S!#5x-Cf>!{l4?!{l%?!{l%zQ1F!s2%!{l0?!{l/!sQ&{!{o2?!{o4?!{o??!{o-?!{o+S1|!{r7zO2!sZ-!{r'?O!#5l-?!{b+}O!#5o3?!{O&S1~O!|;'@!sW'20!|;6!sX+21!sm,@!s;+2!|A&23!|A3?!|A%S24!{H0!sv$!|D3!s;$`!s;7a!s;7b!s;7!|D0!s8$!|D1!uT'!|D7!xv-!uQ$Cf@!u2%5Q1F!s2%!xv0@!xv/!sE$!xs2@!xs4@!xs?@!xs-@O!#5d=25!xp%@!xp1!tQ%2Q20!xa+22!xO+A!xO+6!xO6!x:'!xL,AO!#5d/27!xI3@!#5d5@!xF7@!xF7@!xF7@!xF7@!xF4@!xF66!xF9Q1efB!#3W/Af?O!#3W0!s8&!#5b8D!#5b:B!#5bK28!#5b$@O2S29!#5b]@!u14!s8&hQ28Q!t%S!#5b'!{X$B!{X%B!xA%F!s/'!{U-C!{U/C!|$%:!{X2C!{X4C!{X?C!{X-C!{X+S2;!{[6!tu%!sL$C!s_%!{k%C!{k1!s@+P!s{+!{[$<O!#5]3C!{H&S2=O!|4'D!sW+>!|46!sX'!sj,D!sj+?!|7'@!|73C!#5Z&A!{>0!ss$!|:3!s;$`!s;7a!s;7b!s;7!|:0!s8$!|:2>!|:;!x\-D!x\/D!#535D!xY4D!xY?D!xY-DO!#Cq>D!vv+C!tG&2!sg-!xV'!s@'2>!xG+2?!x5+E!x5+B!x56D!x54E!x5+C!x5'D!x53D!#5F5D!x27D!x27D!x27D!x27D!x24D!x26B!x27Q1efF!#39/EfCO!#390!s8&!#5D8H!#5D:F!#5DLE!#5D$DO2S2F!#5D]D!u14!s8&hQ2EQ!t%S!#5D$!{D'F!{D/F!}T%G!{G2G!{G4G!{G?G!{G-G!{G+S2H!{J<!sL$C!s_%!{J%G!{J1G!#4z/G!{:+IO!#4z3G!{#+JO!{k'H!sW+K!{k6!sX'!sj,H!sj+L!sV-!{h-G!#4w&M!zo0!sp$!{k3!s;$`!s;7a!s;7b!s;7!{k0!s8$!{k2K!{k9!x3-H!x34H!x3?H!x3-HO!#4TC!sI$C!s\%!x0%H!x01!s@'2K!wy+2L!wg+I!wg+N!wg6H!wg4IO!#Bq0O!wg3H!#4Q5H!wd7H!wd7H!wd7H!wd7H!wd4H!wd6N!wd5Q1efJ!~D0IfGO!~D1!s8&!#4O8L!#4O:J!#4OLP!#4O$HO2S2Q!#4O]H!u14!s8&hQ2PQ!t%S!#Bm'!zv$J!zv4K!zv?K!zv-K!zvE!sI$C!s\%!zv%K!zv1K!#4$/K!zf+RO!#4$3K!zS&!{<+L!sT+S!{<6K!{<4L!s8&S2T!#3}8K!#3}&U!zC0K!{?7K!{?7K!{?7K!{?7K!{?4K!{?6S!{?7!wq-L!wq?L!wq-L!wqE!sI$C!s\%!wq%L!wq1!s@'2S!wb+2T!wS+M!wS+V!wS6L!wS4MO!#3i0W!wS3L!#3i5L!wP7L!wP7L!wP7L!wP7L!wP4L!wP6V!wP3Q1efN!}\0MfKO!}\1!s8&!#3g8P!#3g:N!#3gLX!#3g$LO2S2Y!#3g]L!u14!s8&hQ2XQ!t%S!#3g$!zb'N!zb?O!zb-O!zbE!sI$C!s\%!zb%O!zb1O!#3U/OO!#kx:OO!#3R1P!z}+Z!z}6O!z}4P!s8&S2!#t\%S2\!{$3O!#3U&]!z/0O!{'7O!{'7O!{'7O!{'7O!{'4O!{'6Z!{'5!wU1P!wU-P!wUE!sI$C!s\%!wU%P!wU1!s@'2Z!wI+2[!w:+Q!w:+^!w:6!w$,_!w=,QO!#3<0`!w:3P!#3<5P!w77P!w77P!w77P!w77P!w74P!w76^!w71Q1efR!}/0QfOO!}/1!s8&!#3:8T!#3::R!#3:La!#3:$PO2S2b!#3:]P!u14!s8&hQ2aQ!t%S!#3:$!zI-R!zI-R!zIES!zI%S!zI,S!zI1S!~x0SO!~x;SO!~x2T!zd+c!zd6!sU'!sg,T!zv+d!#?L8S!~u'e!yh0S!zd7S!zd7S!zd7S!zd7S!zd4S!zd6c!zd3!w&:!uP$CfT!w&,T!w&1!s@'2c!vv+2d!vg+U!vg+f!vg6T!vg4UO!~J/!vd3T!~G6T!va7T!va7T!va7T!va7T!va4T!va6f!va/Q1efV!|:0UfS!|:2!s8&!~E9X!~E;V!~EMg!~E%TO2S2h!~E^T!u14!s8&hQ2gQ!t%S!~E%!ys7V!ys%V!ys,V!ys1V!}w0VO!}w;WO!}w2X!z6+i!z66W!z64X!s8&S2j!z99W!}w'k!y@0W!z<7W!z<7W!z<7W!z<7W!z<4W!z<6i!z<1!}/%j!uw+Y!uw+l!uw6X!uw4YO!}/?X!}/6X!uq7X!uq7X!uq7X!uq7X!uq4X!uq6l!uq,Q1efZ!zz0YfW!zz2!s8&!},9\!},;Z!},M!sX$0fXO2S2n!},^X!u14!s8&hQ2mQ!t%S!},%!|3-ZO!|32[!y:&!y76[!y74\!y7@[!|,'o!x>0[!y:7[!y:7[!y:7[!y:7[!y:4[!y:5!uW%\!uW0!|7+!u['\!u[4]!u[@\!{l6\!uX7\!uX7\!uX7\!uX7\!uX4\!uX;]!uX2Q1ef^!yk0]f[!yk2!s8&!{v9`!{v;^!{vMp!{v%\O2S2q!{v^\!u14!s8&hQ2pQ!t%S!#kj-Cf^!xj4_!xj@_!{G'r!wq0_!xm7_!xm7_!xm7_!xm7_!xm4_!xm;`!xm4!u+1`!zp6`!u%7`!u%7`!u%7`!u%7`!u%4`!u%;a!u%0Q1efb!xc0af_!xc2!s8&!zn9d!zn;b!znMs!zn%`O2S2t!zn^`!u14!s8&hQ2sQ!t%S!$8\-!x;$b!zA'u!wB0c!x>7c!x>7c!x>7c!x>7c!x>4c!x>;d!x>29fdfb!wY&8O1S2vg00_CS2wQ2vf0O2S2xQ1<Q2vQ19fefcO2f0O3!vg'!s?'gfe!s?/p-0f1!$Zg=jfiO2S2y!sI3;Q!$ZQ$o!$ZQ&!$Z?6Q1>!wE20!yA+!$Y|<gffO2S2zQ1>Q!$YzHQ1efj!yH+f!yA1ifg!{L=l!{L;j!{LM{!{L%hO2S2|!{L^hfgO2S2}!u40h!u4'2{Q!t+SO3i2;2T1pB112;i2<2F!s2%<f1!tE$!$TL'!y3'!vJ$g00<cS2~Q18!ym$3!yC$!xm-1!wu0kfjO2!y5;p!y5jefl!t}-!xQ$h!sP37128S31!vr,2y!vi0!{1$!xw;n!xw;l!xwK!xt%jO2!wkS!we%!w_&0!wY3lfjO2S32Q!wW$g009`S33!sL%f1f0O4O2S34!~--!s\%kO2S35!w^6<!$eL$!sX$2fqf5!wgRQ19fmflO2Q2vQ!#3y-nfm!#3y8pfo!#3yC!tg,9!tg%vf:!tgTeftQ1g!$hK%36!~p;rfq!xw=v!xw;t!xwQr!xw[i2=2F2!s2$=!}^;!u8%!}O7!vf,:!vf%wf;!vf?efvQ1gf:f9O2Q31!zL0=!zL5uftO2Q!z,%!t9'1f;!t9%xf<f2O3O!#J'+f2f<!sB%yf=f3O3Q1efzQ1gf>f=O2Q1gf4f3O2S37!#Dt+f4f>O3g001QS38Q10f?!tR0{fzO!{u&Q!{p+7!{p%!t;%~fBf8O3S39Q1ep+01@Q1gfCfBO2S3:Q1gf9f2O2!#Ei&!uc%pB0!v0$!t5'zfy!t556f?!t5,}fAf7O3g01L_S3!ui'AfA!v<%39!#M'/BO!#G?%2=!tE%S3<Q13!ty$2O2S3=O2Q2w!si$O2Q3!sg$3=f0g02M\S3>f}f{fBfAf@O5!t$-^!t$%^f}O1O!#??%g02O0S3?!sA$3?!sA%!w^-Q!$>a&^f~!s\,Q3?!s<$3?!s<';Q2DQ13fDf:O2O2!#I^+^!$<&$^p+01A!sh1F!sh$p+01B!s?$3>!s2$!sP$f=fFf6!u52=!sp+B!sp1=!sp1!u62>!s]+C!s]1>!s]+!s?&!wK-!$0Z&!s8'BfJO!#Kd03fIf?!uc3@!t:+E!t:1A!t:+F!uc%;Q2WQ13fLfBO2g00McS3@Q3@g02PLS3Ap+01HO1g00QTS3Bg02QjS3C!sh%2O2Q3!vH$FQ1AO2!sh$6KS3DQ3DQ!zX%3DQ2vf0!zW2p+01Jg02S=S3E!#8a$F!sQ%g02TWS3Gg007IS3H!u>&JO1g02U5S3I!t4%kS3JQ3H!tn$g02VSS3KO2O1!{j4g00CgS3L!tA'WgS3MQ1]!s|,YAS3NQ3E!#bB%!t_'O!t_%Q3H!#HF$!sW&!wF%2S3P!t72Q!t2&Q!t,/Q3Ng02ZTS3Q!t,'QO4!u9$>US3R!#GB$3Sn010!s#$20000!s4>1!~A3NfM!t~%TO3Q2\!#=-+!wE$!w=5I!uW&!sn3MfL!#31$g02[kS3UQ2vQ10!s+$!#:6$0f0!#8&,0f0f0i2>1di2?1z!#@l2>12?S3Vg00;`S3W!$vj+!#:31400i2@1epB012@S3XQ3FQ3Tf0O6!zu'EfMO3Q!t_&1!t_-1!t_01f0f1!tU9Yp+01L!tH5!tC%!vC6K!vC:OfN!w3%Zf1!to&1!sV$fO!|u&!s5$LfP!vf$\HS3[!s:&M!si$2p+01Of0fH!~3,^f1!}f+O!}f12!}f+P!s?/EfTO3S3\!#3/+4!#3/35!#3//S3]!s/%i2A3K1g!y=$Ai2B3K1s!s3$Bi2C2DA!s2$C!v7$5!t}&N!u5$fG!u$-!s=$!u'+N!u'0!u=&!s0,!u-/SO3Q3[!s3%Q!#;l,p+01Q!u^%2S3^!w>3L!#;u+!uh&p+01!#v~3p+01T!un0!#;r,6!t;0P!tk%!xP4!xh'O3fb!t;0R!t;7S!t;0!{'%=fTf0fDO7i2D1H!s9$D!s+$A!s+$B!s+$CfQf0f?f;f:O9!sJ%f0O1pB2!s00!s@$<Q3GQ!#5`'IO1Q3IO2Q!#5V'GQ!#5Q'!#6xD!#4T%K!#4T+KO1Q!#5V6_!#5V5K!#5V'!s}L!#5N0S3`Q!#5D@Q3ZO3Q2`!#4w13OQ3T!~e,0Q3XQ3_Q3Z!#300N!#30<3Yg02\dS3a!vh&MO1Q1H!s0+F!s0+B!s0+C!s0&g02^ES3b!s5+0khS3c!sN'!{Q%!sN%_^S3d!s5,a9S3e!s5,bXS3f!sl,KES3g!sD,d3S3h!s5,eNS3i!s5,fiS3j!s5,hIS3k!s5,ibS3l!s5,k;S3m!s5,lUS3n!s5,n3S3o!s5,oQS3p!s5+30oS3q!s5,2NS3r!s5,3nS3s!s5,5OS3t!s5,6nS3u!uW,EAS3v!sD,8RS3w!s5,:2S3x!s5,;PS3y!s5,=0S3z!s5,>US3{!t$,R1S3|!s5,P7S3}!sS,@8S3~!s5,AWS40!s5,C6S41!s5,DWS42!s5,F8S43!s5,GYS44!s5,I:S45!s5,JYS46!s5,L8S47!s5,MWS48!s5,O6S49!s5,PVS4:!s5,R3S4;!s5,SLS4<!s5,TiS4=!s5,VFS4>!s5,W`S4!zC,3Y@S4@!s5,Z]S4A!s5,\9S4B!s5,]US4!{O,3_4S4D!s5,`PS4E!s5+1b5S4!|8,V!sN,akS4G!s5,cJS4H!s5,dgS4I!s5,fFS4J!s5,gcS4K!s5,i@S4L!t2'!#3W'M!#4V-S4Mg03jdS4!#:<$O1Os!#=v31!#=v7!#4Y%L!t$,L!#5X0S4O!#>=9PfOO4O2S4P!#>=+Q4OfP!#>;&!t&&MQ4MO2fQ!#;3%!s='N!tA,N!tA3Q!#>]+Pf0fI!#>]8P!#>]:Q!#<U0UO3Q!#>0&!#>%$!#=z$!#=t5OQ4Q!#?t/!t{&O!t{,O!t{1!#@;9!s^&P!s^,P!s^4!#@Z-3\!#>H;R!uI%2S4R!#E}4!#>H2!tF&T!tF,T!v{3!#>g3!sZ&U!sZ,U!uZ5!#?'>!#@15!#>w+c!tj3S!t6,S!t68!tg,4!#?98Uf0fEO7!#?4;Rf0f@f<f;!#?4FP!#>fL!|46!#=g14T!#=g3Q4P!wf-!$BV'!u[+f!#B&&S4U!w$-!#>',`!#>D$!#KK93VQ3Wg00SKS4V!%Bd,4W!#J}6!~c&4TQ4P!#>k-QfO!#>k>Q!#>f'N!#>f'N!#>f'N!#>f'N!#>f'!~2$b!s0+c!s0+?!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0+m!s0+n!s0+o!s0+p!s0+q!s0+r!s0+s!s0+t!s0+u!s0+v!s0+w!s0+x!s0+y!s0+z!s0+{!s0+|!s0+}!s0+~!s0'!#=$$!s0$1!s0+2!s0+3!s0+4!s0+5!s0+6!s0+7!s0+8!s0+9!s0+:!s0+;!s0+<!s0+=!s0+>!s0+!wt+!#<0$!s0$A!s0+!xb+4!xb+!#;t$!s0$E!s0+!y<,V!s:+G!s0+!yd+!#;[$!s0$J!s0+K!s0+L!s0'!#9/3!}<$S4XQ!#;G$N!#;GTM!#<I4!~9&S4Y!~<&!#5;2QfP!~S%!#R^,Q4YfQ!#;G1NQ4XO2fR!#;G1!#9J5!tA+[!#;G+Qf0fJ!#;G8Q!#;G:R!s?/QfV!#;GLPQ4[!#<^/!#:g<Q!#;G1P!#;G6Q!s^,Q!s^4!#=D5Q!#=D$!#;Q$QQ!#;Q1S!uS%!wP4N!#;N:!#:r5!w&+\!#;N9V!sZ,V!ua5!#;N>!#=75!yQ&O3fd!tj3!#=:5Q!#;N:\!#;N7Vf0fF!#;N=Sf0fAf=f<!#;NE!#9b%S!#Q$%_Q3[!s7&!#8Z&!#rK%!#}n+!|j&!s#$!|j%g03l=S4]Q!{y'>g03lYS4^Q4Uf0O2i2E2H0!tG$E!u,-<i2F1!$RF$F0102010!tl%F!s:K!y=0Hp!#eh$!#Y/4K!y=2!$dk'!w2+!$_L$!xT1<efJO1g03m8S4_!t0+GfLfBf6f5f0p+01DO8O4i2G3K2g!uL$Gi2H2_!#XC$H!%RW$n20!#>[&1!vY,2!x,2!sRCO4O4Q1ef~Q1gfBfA!#qC$8fAO2O3!y3%!~4%=f5f0f4!y9'!s~?012;!sZ%!s+$2!s+$1!sX-!#a~&1!#a~$!sF$4f0O1!wA+fofnO2S4`Q3SO3Q1>Q4^Q1efsQ1gf7f6O2!#wm+qfp!#wm<u!#wm:s!$'_K4!$Z;%qO2S4!$Y8?O3f0O2!uw/!t1'1021!um$1f0f2O2!wC$=!s+$9!sV-<!s+$6!s+$5!vO21!vOAffdO2!vL&!#~?,ffeO2!$/h:Q2zQ!#}S-2}!#}M32y!#}G3!sr:1efn!w[,mfk!w[=p!w[;n!w[Mc!w[%lO2S4d!w[?!#~<:l!tp'4cQ!shA!$'3A!#}4835!#}-%>Q1efp!tF,ofmO2S4e!v;;r!v;;p!$#_Pn!$#_@!#}{B4`!#}u%!}1-!$%o+!}$&4aQ!{xAQ1g!%mQ$S4f!|+5!~}>!{TBifh!{T+?Q3AflO1!#N;4Q3@Q3@f0Q3BQ3C!yB%gO2Q3BflQ1AO2S4h!#8%4n!#f$&4i!sm'!#gM%fnO!#gJ-flQ!#ur0g03nIS4j!si%2!#g^$!#fh,fn!#Me$k!#fh-!sU%Q!sU%!#f@?S4l!#ta1!uw%<Q3Df1g03o`S4m!xD&!#O[,!v%,g040@S4n!v/&kO2S4o!v/%!tb%S4p!v/5m!v/+q!v/3m!v/1k!v/2Q4j!sd%!v&6m!#ii2!sR%!v#Ir!v#7!#?M%!ue,Q4nQ!x_$!xU$4iQ!v_4!#?w1?!$2o'!#?w4Q4]Q3S!#RG$!{z%<Q3D!t1$m!{A'!#A;4!t[/mQ!w3$!w%$4qQ!u;92w!s|$m!|8&<!#@0=32!xo-Q3A!wT$!xo,e!#tY$!sC'l!sC&!xC$;!s>,0!s>&g040`S4s!#J6%O1!#u7%4tQ!s;%0!ww%!s^'1!s^&S4u!$%j%4u!sP&2!se,g042>f0O1!#y9%!uf%!$3E$000i2I1s!u_$IQ11Q4t!u1$If0fnf1O2!sv&!|E$g043ffpfofnfmflfiO6g0456S4vfpfoQ4eQ1k!$93$O4g046BS4wfpfnO2Q!#Jh&g047US4xQ1k!s@%!uI$3?fpO1O3Q!sV$o!sV-Q!sQ'o!sQ2g048c!#5^&!#64&1jQ1kftfrO2g04:9S4y!%nb%4z!#DE+!v=$Q1^fuO1!#DI&i2J1c!uq$Ji2K1a!s1$KQ1kfs!$9Z$jQ1jQ4vfvfuf0!t4%sO2O4!tx/!w|%S4{Q3?fv!#Lx$!ti,f4Q!tT8z!tT,!tO%!tJ'efy!#8@$f3!#:I:{!#:I:y!#=^L|!#:L$wO2S4}!#9A@!#9u&wfvO2S4~Q1hQ4|Q!s]AO3i2L2RS!uM$Li2M2X!$F;$Mi2N2T!$;g$N!#;C'4vfyfxQ4zQ4~!v}1Q4yf2f1!xw%S50Q3?fy!w+3Q4y!%~<%!w38}!w3;k!$8u%!xW+~f}Q4yf6f5O2f0!tX+!xK%!$7H%ep+01AQ36!wn&!#BN:p+01C!wq:!si$!wt7S51!#?B<~!#?B@O3i2O2X!vz%O!w$4p!$7n'Q4yf9f8!vM%!uZ'5!$${&!$8_%!$>B+!%V-&2p+01Df;!$>H$tO2!v&&EQ1g!%f_%37O3f!%bL%f4f<O3Q!$>B$=!ux$!sk'Hf?f7O3S52Q23!sn+IQ1g!%Xk$S53!#L~$1!$=}+i2P2d!#7D$P!sp,Gf>f6!xa,C!$9N$AO3Q1~!s^%O2Q1;Q!t8$!t6+!t,'?O2!$@G$!sr$JfAf9O3Q3<Q!$>M'BfB!ut/LfCf;O3S54Q1;Q2@Q13!s8$2S55O2S56!$>C'BO2Q3;Q54Q56f1Q3!sT$55f0Q!#Q6$K!t@%Cf;f?fCfB!s]$!{/$CfBO2!tg$@f8!uZ$O8O4!#P@%!tS$Q!$A<$;!sO$3ei2Q2P!#V0$Qi2R2D!s2%R!#P;ADf5f0O!#Ld$!#PgBO!s+$N!wD%i2S2b!wP%S!s^%Q11!yw&@f~Q4y!#P:$S57g04;US58f0O1!~6258!#68$O1S59!$@C+4^!u\&B!$Co$8O2S5:!|n=2O2Q!|B9O3f1!#=e%!u5/S!#FQ$!u#/!tv$=1S5;!tv7;!tv,<!tv85:Q1nf2f~!w{$!tB<i2T1f!}v$T010321!}v&1!}v'f3!&$b$U2f!#U}$U!sc$L!s+$M!su%i2V2d!#d6$Vi2W2b!s2%W!wN/fwfvQ!w:%Q1k!$Ik$S5=!~H,!w5$w!#6C358f4O1!#6A8{O1O3S5>!#6D8xfwO2S5?!#6G+|f{Q58f5O1!#6E3!sq&@!#XN%!xG9@!&&0$!#;&4}!#NML!#7DCA!#<7:~!#7A8A!#7A<|!#7A@S5B!#DN%!#7>8!zD$8f8!wE%!#79/!z-%S5C!|%0!{u;:!{u<Q4f!z\:P!~%5f}f|Q58f6O1Q!}t2!yT%|!tc%D!#5q+@f8f2O3S5EQ1;g04>MS5Ff~!}w%G!$vp,^!u]$3IO3S5!%T$%!#<A%!uL:Bf9!#<3;@!wp9I!wp9!t-;3O2Q!sZ9!#:m$!uW$Bf:f4O3S5JQ1;Q5F!s:%;O2S5K!uU0;!uU+!%Il%!sT'Cf<O2S5M!sT0<!sT+NO1!#<@+!ty9F!$S~$!v%8D!v%9O!v%OF!},$!sZ9O3f0!u?&Ef>O2S5PQ1;Q2!#LF$~!s+$!%{A'}!uW'!%zt%Vp!$M{&O!$On0!sD$^!sD+!sB+g04?YS5QQ!%z-&Q!s2$!sO'!sQ/Q3x!sm$!#wm$!sm1Q3?!sB%?!sB7v!sB%v!sB7c!sB%c!sB7b!sB%b!sB6!%~s&F!sB7{!%cF'!sD'2O3Q24O2!s$9S5R!yB0@!yB+S!yB+I!x:;J!#g}$!yB8H!yB9T!yBOJf;O2Q!sZ9!#C;&f!$T4'C!%z:'S5U!v1-B!$YP+1!%Gg0!%t{%@!s2&!%@D1P!s=+YO2!z',B!z'+I!z'6B!z'+I!w`1!y~%B!y~1I!y~6B!y~+I!y~4B!y~+!sB3v!sB%v!sB7c!sB%c!sB7b!sB%b!sB6!%x<$!y~&!sB3!%jC&!va&!z2-I!z2&!$v?-!um$!zA;O2S5VQ1;Q2=!s+$!%x4&!#Yb$!w;%C!w;+JO!$]@:!sD+!w;3C!w;1J!w;6C!w;+J!w;4C!w;+!sB3v!sB%v!sB7c!sB%c!sB7b!sB%b!sB6!%{a&F!sB62:!w/0J!~;'A!vt;W!~90D!~9+X!~9+M!}1;NfE!~9<L!~99Y!~9ONf?O2Q!sZ9!~9-2C!uu$!}j-F!}j-F!}j9F!}j4FO!$Aq,!yU4F!yU+M!yU7F!yU1M!yU6F!yU+M!yU4!$cu+!sB3v!sB%v!sB7c!sB%c!sB7b!sB%b!sB6!%tr&F!sB62G!yU0M!}^6F!}^?S5ZQ1;Q!%th'2I!w#,GO!$1-,!w#4GO!$W_1!w#1G!w#1N!w#6GO!$5Z,!w#2GO!$8@,!w#2GO!$6N,!w#2GO!$9&,!w#2GO!$9P,!w#2GO!$:2,!sB0!#5k&G!#5k3N!}b'M!vx9[!}`0H!}`+\!}`+Q!|X;RfI!}`<P!}`9]!}`ORfCO2Q!sZ9!#<s-!}Z-I!}Z-I!}Z+S5^!yP&!}]%J!}]4J!y\+Q!y\6JO!$4B1!y\1J!y\1Q!y\6J!y\+Q!y\4JO!$321!y\-J!y\+!sB3c!sB%c!sB7b!sB%b!sB6!%r$$!y\&Q!y\:J!y\4Q!}i6J!}i=S5_!w7&2R!w',K!w'+R!w'%S5`!w-0K!w-+R!w-7K!w-1R!w-6K!w-+R!w-4KO!$971!w--K!w-+!sB3c!sB%c!sB7b!sB%b!sB6!%uv&F!sB7!w-'K!w-4R!}d'U!vs7a!}b0L!}b+b!}b+U!|Z;VfM!}b<T!}b9c!}bOVfGO2Q!sZ9!}b/WQ2V!y$,!$VW+T!y$'d!y$0N!y$+U!y$7N!y$1U!y$6N!y$+U!y$4N!y$+!sB3v!sB%v!sB7c!sB%c!sB7b!sB%b!sB6!%oI&F!sB7!y$'N!y$4U!}06N!}0;S5e!v]0O!v]+VO1O3S5f!v`3O!v`1V!v`6O!v`+V!v`4!$lk+!sB3v!sB%v!sB7c!sB%c!sB7b!sB%b!sB6!%qn$!v`&V!v`:O!v`4V!|b']!vM5g!|`0P!|`+h!|`+Y!{X;ZfQ!|`<X!|`9i!|`OZfKO2Q!sZ9!#Q94^!$T%$!xZ$X!xZ%j!xZ3R!xZ1Y!xZ6R!xZ+Y!xZ4R!xZ+!sB3v!sB%v!sB7c!sB%c!sB7b!sB%b!sB61F!$V8$F!sB7!xZ'R!xZ4Y!|<6R!|<9S5k!v?3S!v?1Z!v?%S5l!vB0S!vB+Z!vB4S!vB+!sB3v!sB%v!sB7c!sB%c!sB7b!sB%b!sB6!%nl$!vB&Z!vB:S!vB4Z!{v'e!v/3m!{t0T!{t+n!{t+]!zl;^fU!{t<\!{t9o!{tO^fOO2Q!sZ9!{t4!x<%U!x<1\!x<'p!x<0V!x<+]!x<4V!x<+!sB3v!sB%v!sB7c!sB%c!sB7b!sB%b!sB6!%i1$!x<&]!x<:V!x<4]!{X6V!{X7S5q!uo0W!uo+^!v6%r!ur0W!ur+^!ur4W!ur+!sB3c!sB%c!sB7b!sB%b!sB61F!%h~$F!sB7!ur'W!ur4^!{0'k!u_1s!{-0X!{-+t!{-+a!y~;bfY!{-<`!{-9u!{-ObfSO2Q!sZ9!{-43xfY!wl+`!wl%v!wl0Z!wl+a!wl4Z!wl+!sB3c!sB%c!sB7b!sB%b!sB61F!%g6$F!sB7!wl'Z!wl4a!z`6Z!z`5S5w!uQ0[!uQ+b!up%x!uT0[!uT+b!uT4[!uT+!sB3b!sB%b!sB61F!%g;$F!sB7!uT'[!uT4b!zB'o!uA/y!z@0\!z@+z!z@+e!y8;ff]!z@<d!z@9{!z@OffWO2Q!sZ9!z@5?f]!wN+d!wN%|!wN0^!wN+e!wN4^!wN+!sB3b!sB%b!sB61F!%e?$F!sB7!wN'^!wN4e!y|6^!y|3S5}!u30_!u3+f!uR%~!u60_!u6+f!u64_!u6+f!u64_!u6+f!u6:_!u64f!y^'r!t{+6!%qB-!%dM$!y\$61!y\+i!xT;jfa!y\<h!y\862!y\Ojf[O2Q!sZ9!y\5vfa!w0+h!w0$6!y@1b!w0+i!w04b!w0+i!w04b!w0+i!w0:b!w04i!w0'u!w0,4!t\0c!t\+j!t{%5!t_0c!t_+j!t_4c!t_+j!t_:c!t_4j!zy6c!zy/S66!xx0d!xx+7!xx+m!wp;n!$Ye$!xx8!%[H7S68!xxOnf_O2Q!sZ9!xx5cfe!v{+l!v{%9!v{0f!v{+m!v{4f!v{+m!v{:f!v{4m!v{6f!v{1:!tO0g!tO+n!tn%;!tR0g!tR+n!tR:g!tR4n!tR6g!tR,S6<!xM0h!xM+=!xM'21!wE:22!%a1$!xM720!xM9>!xMN22fcO2Q!sZ9!xM5bfi!v]'20!v]%?!v]0j!v]'21!v]:j!v]3!sP$!v]3j!v]/@!t10k!t1+2!tP%A!t46k!t442!t46k!t4'S6B!wi0l!wi+C!wi+5!va;6fm!wi<4!wi9D!wiO6fgO2Q!sZ9!#V$4Ffm!v?+4!v?%E!v?6n!v?45!v?04k!v6%F!sb6o!sb46!sb%S6G!v~0o!v~%S6H!v|0p!v|+I!v|+!ut<:!$QE$!v|88!v|9J!v|O:fkO2Q!sZ9!v|5!uy'q!uy4!'K@%S6K!uy0r!uy'L!uy0s!uy+MO1!$JF$!#Z|$2;O!$?}$!%vy%f0Q1aO3S6N!s90bO3S6O!s6,cO3!wv%P!}a'?!w,%!$TF%!$@J&012?!t=&3?!uu$!t=1!tS&!'7a6!s>+bO3!s;5!tO+Q!tc&!tJF!ua&!sY'!s<&<O1f!s\2p+027Q3?ftO1fFO6Q3?fnO1flO6Q1^!s<$RO6Q13ftfnO2S6ReQ6R!vu0<!u^&;Q6P!wg&!$D7%!&4Z,6N!wk'6g0130S6S!yD$O1S6Tg013Pp+02@O1Q3RQ!sB-UO3S6VO1S6WQ1@Q3?fxO1g00ZRg01>Ip+02AO1Q1IQ4V!s%N!%4z%6!&;q$!s$;2S6!%|Z'!uA06V!xz,xO!$4/%6Z!sP0!yZ%!uS$90!uS'!uF%[Q!sR1!#74$!x56!vy,!yD2=!y\&S6\!sA8!{'$]!s>5!yb&!wm%f!uX$!&U0,6\Q!w,$f2Q!uo8\!uo+f2!uj&_!uj1]Q6[Q!s;1!uS/!z++uO1fG!yy%uO1fSO6Q14p+02>fuO2S6`eQ6`g04A6p+0!s^%>fvfpfkf1f0fdf`f\!uQ$!s%&g04BGS6ag04BgS6bg04CSS6cg04D?S6d!sI%DhS6e!s1%EQ!w+$W!xx%2S6fg04F2S6g!sF%F[S6hQ!s%$g04G:S6i!yH%jO1S6kO2S6lO3Q!t$$Q!s[$Q6jO2S6m!s:1hQ!s_$2S6n!s9'iO2S6oO3S6pO3S6qO3g04GYS6rO2Q6aQ6bQ6c!sl'l!s/'e!s+$fQ6mO3S6s!s=4nO3Q!s|%tO3O3Q6!$c?$HES6uQ6bO1!s<%S!s2$g04HeS6v!sc$v!uh%ICS6w!}-$f2g04IaS6xQ10f4O2O4f1!sN%Q!s:%3O2S6yf4Q!sX&O4O4g04J?S6z!s7$g04J]S6{g04KAS6|!s;'KlS6}g04LKS6~Q6~g04LkS70g04MKS71Q!sQ&Q6}Q!sG$Q!sB%oS72!tu%NZS73!xc$!%?x%2S74g04O=S75Q!sA+!~B,76O2S77!to$OdS78O7Q3RQ6~O1Q6{!t?7Q!tV9Q!tQ$!t1'KO2S79Q!tB+4WO2S7:O4Q!t0e:!s}$7!sr3!s[A!tZ%4!s[&O8O8O8g04PD!s[+70O2S7;g04Pff0f2!$n]&!$js%3Dg04QX!%$b$Q4nO3dg04RD!ue$Af1O3O4S7<i2X4__ffpB212Xi2Y8__varmap!s8$Yi2Z5__wit!s5$Zi2[4__x!$VO$[i2\4__x!~m%\i2]4__x3!s4$]i2^4__x4!s4$^S7!$`k$!s%+!#;A$f3O3S7>Q7>!s8&4f5!#;{&f3f4!#:|+!s+012[!s+$!%l$$]!s+$^S7?f0!#?P/!'I<%F!s2&!#?{+w!s?&fwO1f5f9p+01gO7i2_7__arith!ud$_!t{&!}|3sQ6p!}J&Q!}E+!}C'Q!}>-!|n&2O2S7@f2!|n,f1!s2,S7AQ!|v&!yvY!zu-1LO2S7B!yL&S7C!zx_g04RcS7!yH%OO2S7Eg04SFS7FQ!t2+!{5JEQ7FQ79!{5-Q7;Q7<!z5%!z%%!yx%!yp%!yh%S7G!yF00f1O3S7HQ1@Q1O!vv%IQ7I!y5;S7Jf0!xo/!x`%!x^$cO4!xS:q!xH;!woF!w7cSmS7K!vP$BQ!w@&QO2S7LO3g04TPS7Mg04U7!sI$!sF%RO2g04UZQ1SO!v=$N!waQK!y['LO3Q7MQ!sf+!wlK!v_&7HQ1PQ1Df2!&t,+S7OQ7O!we;!wb<_!wb'f3!#J'/vO1g00]gS7P!&SQ$!$:#&wO!$:#2!s8$V!~d'3!sN&x!sN&S7QfYQ7Qf0i2`1Y!u>$`!%-E&!sg%x!sg+?!sg$!#GJ%V!#D&&10Q1Pf0!&B^%!#AE%1Lg04V8Q1RQ1TO!&C,$A!wi$S7R!#L]&!s?-U!#Bu&S7!'&1'@!sY,TQ1?g04V`!sw%!#Id$!$}2$a2Ha!tE$aQ!sM$!s^'!w;$!%Ux-ap!&#R$?Q7Tf2!|Q$!t~%KQ7TQ!sQ$12Kf3Q2wg04WDg04Wj!tQ'O2Q7ReO1Q7S!xT&!#5e5!#AQ'!s%2kO1S7VO1S7W!#=Q$XO1S7YO1S7ZO2S7[!sg07!w]$\!s4'XO2S7]O3S7^!#6i%S7_!tI&!s/~!s/~!s/~!s/D!ws57Z!#BK$`Q!w#-a!s^'!s/~!s/&!t`,!#Fr&!x\%b!xo'WO2!tf+c!s[3!sM,V!sM-d!sM7l!sE+e!sE7m!sE+f!sE7n!sE+g!sE4[!u84\O3Q7bO3S7h!s^+i!s}7o!sE+j!w#{!s/cc!s/4!v}'!vg+!sA?!vl'!vV+!sSP!vK,`Q!vj+!sK'j!s/4i!t;4f!t24d!tV4j!s\X!sJG!s8/!#Nm+!s$~!s$~!s$;!#Fn2!#P{%!s632!s6'yf3!#Pn-O4!#B&Ag04XKS7k!#O9Z4VQ4WO1S7lO2S7mQ75!#Ag&IQ!%ix%!s%$!#[{$S7n!#[l$S7oO2S7p!#A:&6!#CWC!tpW!t]1!#R?%J!#]d&!tf$!u3%q!#]Z0S7rO2S7s!tlM!tUF9!#RDHg04XoS7t!t6V9!ue6!uQ'S7uO2!#Kw'vQ!t/f4VQ!x=%S7w!t&-x!t&j!wu&M!w[,y!t4-z!t4m!t7&L!xn/{!t9-|!t9j!t<%7l!t4,}!t4-~!t4m!t7&6!uG-80!t9,81!t9_!}i'!sSH!|P+!s$0!|\a!#YQ%O2S82Q7F!#46+!#]o%83!#NW3!ud:!{l=!{&=!z6=!y==~Q81!uv-8!s$'!#O\F!#[+$Q1!#Zp02Q7oO3Q1!'jB'!#Zh$Q7rO3S84!s?34f2!#pJ,f3Q7u!s62w!s62y!s62{!s62}!s6180!sF2oO3Q8!$|:1!#j^%5O!&qc+f5!tY25!tY25!tY25!tY25!tY&!s3&80O!&l,,!#]k7!#]w=f!#ld%1!'yt$p+02!$oX'2FO1f8f;f]p+01Gp+027O8!#SE$i2b7__sat1!s7%bi2c!s7&7!s7$ci2d2z!#^+$d!s8%!sO%!#nE2!'we6!s>+`!s>:a!s>:b!s>:!&o[-!s;+!&o^/eO1Q1VfyO1!%?<'`f0O!%Q6-!%?9$11000i2e1X!sK$e!#u9/=!#Tm$4s!%oE$012?f}!#V^%fTO6f2OAg04YSS85p+02>!#{H%?fvO2!s2+p!#~C$!s4$@fwO2!#|#0O2S86!#|:1!su%Af0!s]&Bfs!sk%e!s4$!#|h3!&je%!#}f4!%IM887!#}fNCftO2Q!sZ9O3i2f2T3!z=$!tJ$!sg-!t`$!uA%E!%\8&!sB%f2f0O4S88!t1&FfwO2S89!uY+F!uF,1!&`h$0O2S8:Q1nf3!tc$!uO7!u8;GfxO2S8;!vC:E!sr7!$$L;!u^&!uP'F!uP23Q2~Q10f0O2O4S8<Q8;!xl+HfyO2Q!x\:I!so26!so&3O2O4!%kG$!v9$J!%oe$4!y^3!xu?I!uXW!x89M!tu2:!tu&7O2O4Q88!tv+N!%J4$8!$,B-1Q!x1-K!tc7!w%7N!tA2;!tA&8!tA%<O!$5++f1!&lb$!%>F%2Of<f!&h/&wQ13!s5$!#7r%!tt$PQ1gf=f:O2Q1gf5!&fI$f!#:-'f;!%PC'!#3v$!t#'Sf@f8O3S8!%-G$7Q13!s8$2O2S8>!t,+TQ1gfAf>O2S8?!%Jb$1O!%PT,g2g!#_K$g!t%,R!%QF$!s~$3Q13!s5$!u&&;Q8=Q8>!t++!s{'>O!%PJ,2UfBf:O3Q56Q!&eM,<!td+XQ1gfEfB!uk%=!%Nx$f!%5t,FO!%5\%2J!#<u&3fGf?!%PU$!v:%EfE!w0/[fHf@O3S8@!tB$OQ13!s8$2S8AO2S8B!%QC'E!sl%8@Q8Bf5Q3!sT$8A!&t/%!%Ph'2[Q1gfH!%,s$gf@fEO!%Pn$h3GE!#sB$hi2i2P!%~8$i!%PoBi2j2D!sR%j!%QCC4!%QCKf!x,%f!~#,L!zm29!zm&6!zm$!sB11Q3R!#8T$4S8C!%O0,2MQ1gf:!%K?$nf!w%$J!wm%!#em%f!|K/112?!t_&9i2k2e!sJ%k!%|_;9f1!&'8%!#vw$fi2l2g!#;'$l!uC-DQ8C!#4l%EfvO2O3Q89!#4q:G!uT24!uT,!#4o,HQ1nf!#8d$!#4rNG!#4rlK!tv28!tv,!#4p-LQ1nf9p!#6>$S8D!#4v9!sC$E!#4yH!y25!tH-<!xn2nf:!xe&!#;I$1!xn1!z74J!t'27!t'/C!}c/K!%M5$g04Z_S8!+_+%!uj&8DQ8E!#3S,M!%K0$Q8Ff;O1g04[jS8Gp!#6[%6!s[$!y}$6i2m2F!|p%m!|v<0!|J/!vS2?!&;[%9!z{S!{q4!sn&i2n2e!s2%n!stI2!vw$212Qi2o2GB!s2$oi2p2NF!sn$pi2q2Bo!s2$qi2r4Blen!s4$r!#40Ds2Bz!s2$s!sREt2Bw!s2$t!sREu2Bh!s2$u!sREv2Bt!s2$v!sREw2B!&3B$w!sR+1!sR;x2Bl!s2$x!sREy2Bi!s2$y!sREz2B!%r|$z!sRE{3Bb8!s3${!sSE|2Bb!s2$|!sRE}3Bp!xb%}!sSE~2Bp!s2$~!sRC!wHC!s+$!%diB!%b-9!%Y+/!%b&0!%aq$!%Y+$8H!%Zi+@!$Vq:Af8O2Q!%\a<2f|O!%bM?!%bHA8O!%|#$!%bB5!s+$W!uM-wfv!uF&Q!%a}-<Q!%a}8;!%a}+!%ag7!%a^3;!%a^'!%aL'nf7f{O2Q!%^vF;!%^v+!%^d1nf:f~O2!%^9U;!%^905D!wy0nf8f|!#<85!x&+2!x&<!%hdD!tO0!y\'8HQ1;Q5E!s+$GQ5HO!%^u,nf9f}!#@D$3f}!y,%Q!%]=%KQ5L!#FE$5MQ5N!s[&EQ1nf=!vD$!s^%7!s2&!%['$!%Zw&5RQ5S!sY&IQ1nfAp!&B6%1nf;!s2&!$P/,5UQ!%P;'5WQ5X!sb&MQ1nfEp+01J!sb%?!s2&!sb-2CQ!%FA'5[Q5\!sb&QQ1nf!&O}%!sb$!&Pw%!tF0^Q!%<<$5`Q5aQ5b!sb&UQ1nfMp!&JQ%1nfG!s2&!sb/dQ!%2p$5fQ5gQ5h!sb&YQ1nfQp+01V!sb%K!s2&!sb/jQ!%&@$5lQ5mQ5n!sb&]Q1nfUp+01Z!sb%O!s2&!sb/pQ!$zL$5rQ5sQ5t!sb&aQ1nfYp+01^!sb%S!s2&!sb/vQ!$sP$5xQ5yQ5z!sb&eQ1n!#\[$b!sb%W!s2&!sb/|Q!$m8$5~Q60Q6!$k,,nfap+01f!sb%[!s2&!sb-63Q!$gm$65Q66Q67!sb&mQ1nf!s0$j!sb%_!s2&!sb/9Q!$bd$6;Q6<Q6=!#A5%1Q1nfip+01n!sb%c!s2&!sb/?Q!$^?$6AQ6BQ6C!sb&5Q1nfmp+022!sb%g!s2&!sb/EQ!$Z_$6GQ6HQ6I!sb&9Q1nfqp+026!sb%k!s2&!sb/KQ6LQ6MQ!#B\$<ftfn!sb$fi!#NT'Q1CftO!%]Y,!s;%B!s;+S8I!s>$!%HQ,t!#\r$J!s8$!s5$!$<t$8KO2S8L!sm-F!sC%!$@l&t!$YW%8M!sv'O!sJ&O2S8N!t3-\Q1]!s>$!s@$O!#`c-!sy$7!&br,!s8%3IO3O2S8PO2S8QO2S8RO2S8SO2S8TO2Q!$2}/t!$<71S8U!#yl+xQ10f!tF$V!$A5e8!#nC+W!#ke'8W!#j%BS8X!#:2&0f0!&OI,f!&OD3[S8Yf!x7$uO1fc!#;`%_Q3;Q8IQ8TQ8XQ!sH%B!sH$_!sH0LQ8S!s/$JQ8Kp-!$6F$!v6%!v1+!v#Dg04];S8Z!vCU!#o7%!#xx&S8[g04]_S8\!s[7f3O6S8]!#oO,8[!vhCi304__p1pB0130!uX&!z$'f0O2S8^f1O2Q!$WH&!#jD+3!wA$!{K$u!{K&!s2&f[O3!vc%!vQ[Q!vL:8]!ylEFQ7E!vO+_!v+/_!#pqF!u|-f1Q1@f0!%^$'@f!u]%!v$<A!uw&!v$6O4!y^$MQ8RQ7=Q!$Lc3<!$Lc,!+w</!su&F!su$3!#=c$eO7!zc-NQ8QQ7GQ!$G\,!sh$!sY%!sW$a!$G\'3;Q8OQ8P!w]Z[!yrN!{$$^!yP2f0!#4n%uO1O1!&T#'!y@'10Q!#3t-!$-b17@!$->C!#3|G!#x`&S8`!#xcB!|y:4O6Q8`O7!#w[L!yn,!$HB$Wf!#4b'!'Mq$!yl3!#t4$!yr%!#7r&u!#8+&3I!$`D&1!xI'!#`|$!#a&%8FftO1eO6i312FI!tO$!#Th$q!s+$r!#MBGs!sLHt!sLHu!sLHv!sLH!#SFC!s+$x!sLHy!sLHz!sLH{!sLH|!sLH}!sLH!#Rr~!#Rr=!#Q7,!&/6/1!#Q7M!#Q{:!sj$4f3!$MM$!sl%2!sl$2!tX$2!sr$212Ni322CKpB213!&OP'!s2%!&`}\!sV8!#>S&!~E%9i333LibpB0133i342Lo!s2$4!wS21!w33i354Lpo!s4$35!sTE64Lpo!t6%6!sTE74Lpop!sT$7!sTE82L!t$%8!sRE93Lzw!sS$9!sSE:4Lz16!sT$:!sTE;2Lz!sR$;!sRE<3Lp!uV%<!sSE=2L!sR%=!sRE>3L!#\~$3>!sS?!yx'2;Q1ef7g04^CS8af8f6!#fR$af8f5f4O3O3ei3?1!{`$3?i3@1G!s1$@i3A2GE!s2$Ai3B2DR!s2$!&Bt$Ti3C2s!z}$3Ci3D2s!#Bv$Di3E2h!wt%Ei3F3gzh!s3$Fo").
Qed.

(* ===================================================================== *)
(** ** The tail twin (core_tail: the trailer) *)
(* ===================================================================== *)

Lemma puts_kp : forall cs s, ds_bi_valid (puts s cs) = ds_bi_valid s /\ ds_wrap (puts s cs) = ds_wrap s
  /\ ds_pending_buf_size (puts s cs) = ds_pending_buf_size s.
Proof.
  induction cs as [|c r IH]; intros s; [repeat split; reflexivity|]. cbn [puts].
  destruct (IH (put_byte s c)) as (A & B & C). rewrite A, B, C, pb_bi, pb_wrap, pb_size. repeat split; reflexivity.
Qed.

Lemma sw_proj : forall s v, ds_pending (set_wrap s v) = ds_pending s /\ ds_pending_out (set_wrap s v) = ds_pending_out s.
Proof. intros [] v; split; reflexivity. Qed.

(** the trailer's bytes, the flush and the wrap negation keep the twins related *)
Lemma trailer_tail : forall hb a1 a2 L, DRELh hb a1 a2 -> ds_pending a1 = 0 -> ds_pending_out a1 = 0 ->
  0 <= ds_bi_valid a1 <= 16 -> ds_pending_buf_size a1 = arr_len (ds_pending_buf a1) -> 16 <= ds_pending_buf_size a1 ->
  0 <= cs_avail_out (ds_strm a1) -> zlength L <= 8 ->
  let x1 := flush_pending (puts a1 L) in let x2 := flush_pending (puts a2 L) in
  let y1 := if 0 <? ds_wrap x1 then set_wrap x1 (- ds_wrap x1) else x1 in
  let y2 := if 0 <? ds_wrap x2 then set_wrap x2 (- ds_wrap x2) else x2 in
  (if negb (ds_pending y2 =? 0) then Z_OK else Z_STREAM_END) = (if negb (ds_pending y1 =? 0) then Z_OK else Z_STREAM_END)
  /\ DRELh hb y1 y2 /\ (ds_pending y1 = 0 -> ds_pending_out y1 = 0).
Proof.
  intros hb a1 a2 L DR P0 PO0 Hb Lz Lz16 Lo LL. cbv zeta.
  pose proof (zlength_nonneg L) as L0.
  assert (POa : PO a1) by (unfold PO; split; [exact PO0 | lia]).
  destruct (puts_rel L hb a1 a2 DR POa ltac:(lia)) as (DP & (Ppo & Pp) & PP & HP).
  pose proof (puts_kp L a1) as (Kb & Kw & Kz).
  unfold HF in HP. injection HP as Hpo Hlen Hstrm Hsf.
  assert (DF : DRELh hb (flush_pending (puts a1 L)) (flush_pending (puts a2 L))).
  { apply flush_pending_relG; [exact DP | lia | lia | lia | rewrite Ppo, PP, Hlen, Kb; lia | rewrite Hstrm; lia
                               | unfold POB; rewrite Ppo; intros C; contradiction]. }
  pose proof (fp_po0 (puts a1 L) ltac:(lia) ltac:(lia) ltac:(intros; exact Ppo)) as PZ.
  pose proof (dr_ctl _ _ _ DF) as (_ & Ep & _ & _ & _ & _ & Ew & _).
  set (x1 := flush_pending (puts a1 L)) in *. set (x2 := flush_pending (puts a2 L)) in *. clearbody x1 x2.
  rewrite Ew. destruct (0 <? ds_wrap x1).
  - pose proof (sw_proj x1 (- ds_wrap x1)) as (S1 & S2). pose proof (sw_proj x2 (- ds_wrap x1)) as (S3 & _).
    rewrite S1, S2, S3, Ep. split; [reflexivity|]. split; [apply set_wrap_relh; exact DF | exact PZ].
  - rewrite Ep. split; [reflexivity|]. split; [exact DF | exact PZ].
Qed.

(** r16: the trailer keeps the status *)
Lemma tail_status : forall s f, ds_status (fst (core_tail s f)) = ds_status s.
Proof.
  intros s f. unfold core_tail. ifs; [reflexivity | reflexivity |]. rewrite trailer_puts. cbv zeta.
  ifs; cbn [fst]; repeat first [rewrite st_wrap | rewrite fp_status | rewrite st_puts]; reflexivity.
Qed.

Lemma tail_twin : forall hb a1 a2 f, DRELh hb a1 a2 -> FO a1 ->
  snd (core_tail a2 f) = snd (core_tail a1 f) /\ DRELh hb (fst (core_tail a1 f)) (fst (core_tail a2 f))
  /\ (ds_pending (fst (core_tail a1 f)) = 0 -> ds_pending_out (fst (core_tail a1 f)) = 0).
Proof.
  intros hb a1 a2 f DR F. destruct F as (P0 & PO0 & Hb & Lz & Lz16 & Lo & _).
  pose proof (dr_ctl _ _ _ DR) as (_ & _ & _ & _ & _ & Em & Ew & _).
  unfold core_tail. rewrite Ew.
  destruct (negb (f =? Z_FINISH)); [cbn; split; [reflexivity|]; split; [exact DR | intros; exact PO0]|].
  destruct (ds_wrap a1 <=? 0); [cbn; split; [reflexivity|]; split; [exact DR | intros; exact PO0]|].
  rewrite !trailer_puts. cbv zeta. rewrite Em, Ew.
  destruct (ds_wrap a1 =? 2); cbn [fst snd];
    match goal with |- context [puts a1 ?L] =>
      pose proof (trailer_tail hb a1 a2 L DR P0 PO0 Hb Lz Lz16 Lo ltac:(cbv; congruence)) as T; cbv zeta in T; exact T
    end.
Qed.

(* ===================================================================== *)
(** ** The bad-window path of DEQ_DEFLATE *)
(* ===================================================================== *)

(** DEQs's other conjuncts carry over a step that keeps the window fields on both twins *)
Lemma deqs_frame : forall s1 s2 t1 t2, DEQs s1 s2 -> DREL t1 t2 -> wproj t1 = wproj s1 -> wproj t2 = wproj s2 ->
  (ds_pending t1 = 0 -> ds_pending_out t1 = 0) -> GZE t1 t2 -> DEQs t1 t2.
Proof.
  intros s1 s2 t1 t2 (DR & HZ0 & PO & BS & LK & DC & HW & _) DT W1 W2 P G.
  unfold wproj in W1, W2.
  injection W1 as Wwin Wprev Whead Wss Wlk Wbs Whw Wma Wlv Wws Whs Wins.
  injection W2 as Vwin Vprev Vhead Vss Vlk Vbs Vhw Vma Vlv Vws Vhs Vins.
  unfold DEQs. split; [exact DT|]. split.
  - (* zlib 1.4 (the HZ restatement): the pair reads fields wproj holds *)
    apply (HZ14_by s1 s2 t1 t2 HZ0); [unfold hz14f; congruence | exact Vprev].
  - split; [exact P|]. rewrite Wbs, Wss, Wlk, Whw. unfold dcells in *. rewrite Wwin, Wprev, Whead, Wws, Whs.
    split; [exact BS|]. split; [exact LK|]. split; [exact DC|]. split; [exact HW | exact (proj1 (gze_deq_gze t1 t2) G)].
Qed.

Lemma wb_strm : forall s st, dslp_window_bad (set_strm s st) = dslp_window_bad s.
Proof. intros [] st; reflexivity. Qed.
Lemma guard_strm : forall gzh s st ai ao f, dslp_deflate_bad gzh (set_strm s st) ai ao f = dslp_deflate_bad gzh s ai ao f.
Proof. intros gzh [] st ai ao f; reflexivity. Qed.
Lemma gzp_strm : forall gzh s st, gzp gzh (set_strm s st) <-> gzp gzh s.
Proof. intros gzh [] st; reflexivity. Qed.
Lemma gze_strm : forall s1 s2 st, GZE (set_strm s1 st) (set_strm s2 st) <-> GZE s1 s2.
Proof. intros [] [] st; reflexivity. Qed.

(** DEQ_DEFLATE when the 14x guard lets a call with a bad window through: the call returns before any compressor,
    so the twins stay related and the window fields stay as they were.  [GZE]: the twins' gzindex agrees in the
    header states that read it (a call can enter mid-header, E15) *)
Theorem deq_deflate_badwin : forall gzh ds1 ds2 zc f,
  DEQs ds1 ds2 -> GZE ds1 ds2 -> LF (set_strm ds1 (cstrm_of_call zc)) -> gzp gzh ds1 -> dslp_window_bad ds1 = true ->
  dslp_deflate_bad gzh ds1 (zlength (zc_input zc)) (zc_avail_out zc) f = false ->
  snd (deflate_gm gzh ds1 zc f) = snd (deflate_gm gzh ds2 zc f)
  /\ DEQs (fst (deflate_gm gzh ds1 zc f)) (fst (deflate_gm gzh ds2 zc f)).
Proof.
  intros gzh ds1 ds2 zc f DQ GZ L G W B.
  unfold deflate_gm. cbv zeta.
  set (st := cstrm_of_call zc) in *.
  assert (DS : DREL (set_strm ds1 st) (set_strm ds2 st)) by (apply set_strm_relh; exact (proj1 DQ)).
  pose proof (wp_strm ds1 st) as WS1. pose proof (wp_strm ds2 st) as WS2.
  set (s1 := set_strm ds1 st) in *. set (s2 := set_strm ds2 st) in *.
  assert (W1 : dslp_window_bad s1 = true) by (unfold s1; rewrite wb_strm; exact W).
  assert (B1 : dslp_deflate_bad gzh s1 (cs_avail_in (ds_strm s1)) (cs_avail_out (ds_strm s1)) f = false)
    by (unfold s1; rewrite guard_strm; exact B).
  assert (G1 : gzp gzh s1) by (unfold s1; apply gzp_strm; exact G).
  assert (GZ1 : GZE s1 s2) by (unfold s1, s2; apply gze_strm; exact GZ).
  assert (A1 : acc s1) by (destruct L as (Lpo & Lp & Lpp & Lz & Lz16 & Lzw & Lb & _ & _ & _ & Lo & _);
                           unfold acc; repeat split; lia).
  clearbody s1 s2.
  rewrite !deflate_core_g_front.
  pose proof (front_twin gzh 0 s1 s2 f DS GZ1 G1 L) as T.
  pose proof (wk_front gzh s1 f) as WF1. pose proof (wk_front gzh s2 f) as WF2.
  pose proof (guard_no_blocks gzh s1 f) as NB.
  destruct (front_spec_g gzh s1 f) as [a1 c1 | a1 | a1] eqn:F1;
    destruct (front_spec_g gzh s2 f) as [a2 c2 | a2 | a2]; cbn [FR fo_st] in T, WF1, WF2; try contradiction.
  - destruct T as (-> & DA & PA & GA). cbn [fst snd].
    pose proof (dr_ctl _ _ _ DA) as (_ & _ & _ & _ & _ & Em & _). rewrite Em. split; [reflexivity|].
    apply (deqs_frame ds1 ds2 a1 a2 DQ DA); [congruence | congruence | exact PA | exact GA].
  - exfalso. exact (NB a1 A1 G1 W1 B1 eq_refl).
  - destruct T as (DA & FA). pose proof (tail_twin 0 a1 a2 f DA FA) as (E & DT & PT).
    pose proof (wk_tail a1 f) as WT1. pose proof (wk_tail a2 f) as WT2. unfold wkeep in WT1, WT2.
    pose proof (tail_status a1 f) as TS1. pose proof FA as (_ & _ & _ & _ & _ & _ & FS).
    destruct (core_tail a1 f) as [b1 r1]; destruct (core_tail a2 f) as [b2 r2]; cbn [fst snd] in *.
    pose proof (dr_ctl _ _ _ DT) as (_ & _ & _ & _ & _ & Em & _). rewrite Em, E. split; [reflexivity|].
    apply (deqs_frame ds1 ds2 b1 b2 DQ DT); [congruence | congruence | exact PT | apply gze_of_busy; rewrite TS1; exact FS].
Qed.

