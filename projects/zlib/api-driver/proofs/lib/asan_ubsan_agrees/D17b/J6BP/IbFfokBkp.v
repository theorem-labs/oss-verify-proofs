(*         (ZIB_P, LEN group): the plain-image (P) twin of             , on        's J6P out10 and P-IFW's              
   (                       IfBkRun -> IfBkRunp, If6_run -> If6_runp, J6U InffastCtx -> J6S's). *)
(** * J6B/IbFfokBk — FFOK_BK: inflateBack's LEN fast call is safe and stays in the window's free room (g-residue,
              ;           's        piece, the inflateBack twin of                     )

    - [trip_ok_ob]: InffastSafe's trip check never reads the output buffer's bytes;
    - [loop_rel]: IfBkRun's back-mode loop check [loop_ok_bk] is InffastSafe's [loop_ok] on the same call with any
      window ([xwin]) and any output bytes (InfBackFast's [fast_trip_rel]);
    - [loop_okN2]: InffastFfOk's [loop_okN] with the output limit [x_end <= NO - 257] (the window can be larger
      than [wsize]) and the measure [x_end - o];
    - [ffok_bk]:           's statement, with two premises more (both are [bk_finv] conjuncts): the input bytes are
      bytes, and [wnext <= wsize].  The second conjunct is InfBackFuelFastB's [back_fast_mu]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateInv
  InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvDec InflateInvTab InflateInvFastA InflateInvFastB
  InflateInvFastC InflateGarbBase InflateGarbFast InfBackFast InfBackFuelFastB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InffastSafe InffastFfOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require InffastCtx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IfBkRunp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IbFastShift.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenFast1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfBkNowin.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_IbFfokBkp () := KReplay.lz_vm "##c0I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!t%l<!t%&State=i!s3%_state00!uw,7Numbers7BinNums1Z!tRn!uU2s00C!t%k6ZIface3arr!x<25Logic2eq!u]/!x724bool00C9!t\Z3J6S;InffastSafe9dodist_okC!vZw7fset_obK!u`;1K!{8@1C!s_78eq_ind_r!u&x5fdropC!{5x9code_bits!}a<4andbC56Stdlib6ZArith6BinInt1Z3leb!ulx6f!teBneg!te>eq!sC=4land!vny7!vn$opK!~u?2!sD=8positive!sKI3!t6@1!w|>t!w|y9!|n$dist!v~y8!v~$val!v<G!uv>add!uvx4f_inK!#6'@1!#3+ypull!}A{!x@p!#9h%6wrap32!u%{hol!xRy5zmas!#:=x5f_len!t%{out!{x=su!~py5x_beg!#=cxx_whave!yXyx_sane!#@glwindow!#@g~t_op!t~`:!t~&Ctx8ctab!zKp!#7n/;is_distcode!#<x~a!#4d\4D17b4J6BP9IbFfokBkp<!x3+_o!|=qBack!#</$!v6$!t,{8f_len!t+~ou!u2|:!{I&!u4}dr!t+}<!#AP'!yQ~bits!t,~hold!t,{7f_i!zW`!}f75if!sys9fpull_ob!#P8A2!#90k8do!}j$!#9/x8!zV$len!t~mpull2!t~{!wF%2_if!t,x7x_d!#Ceo!#:3/:is_len!#;<_!#:67!#Y+'!{Us;!x;'!t#s=!x6+_ob1!#3Yw;!{A'_ob".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*         ,      step 1 (proof only) *)
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(* ------------------------------------------------------------------------ *)
(** ** the trip check never reads the output bytes *)
(* ------------------------------------------------------------------------ *)

Lemma pull2_ok_ob : forall IN f ob, pull2_ok IN (fset_ob f ob) = pull2_ok IN f. Proof. reflexivity. Qed.
Lemma window_ok_ob : forall x ON WN f ob, window_ok x ON WN (fset_ob f ob) = window_ok x ON WN f.
Proof. reflexivity. Qed.
Lemma fpull_ob1 : forall x f ob, fpull x (fset_ob f ob) = fset_ob (fpull x f) ob. Proof. intros x [] ob; reflexivity. Qed.
Lemma fpull2_if_ob1 : forall x f ob, fpull2_if x (fset_ob f ob) = fset_ob (fpull2_if x f) ob.
Proof. intros x [] ob. unfold fpull2_if. cbn. destruct (_ <? 15); reflexivity. Qed.
Lemma if_ob : forall (c : bool) A B ob, (if c then fset_ob A ob else fset_ob B ob) = fset_ob (if c then A else B) ob.
Proof. intros [] A B ob; reflexivity. Qed.

Ltac ob_rw := repeat first [ rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackFast.fdrop_ob | rewrite fset_len_ob | rewrite fset_dist_ob | rewrite fset_op_ob
  | rewrite fpull_ob1 | rewrite fpull2_if_ob1 | rewrite if_ob | rewrite f_in_ob | rewrite f_out_ob | rewrite f_hold_ob
  | rewrite f_bits_ob | rewrite f_len_ob | rewrite f_dist_ob | rewrite f_op_ob | rewrite window_ok_ob
  | rewrite pull2_ok_ob ].

(*                           (G05 speed help for         ;    ; proof-only, statements unchanged): ob_rw's rules, each
   exhausted per pass (ob_rw tries the 16 rules one rewrite at a time, every failing rule a walk over the expanded
   dodist_ok body: 5.4 s u in one sentence); passes as separate sentences, ob_rw's own Ltac unchanged *)
Local Ltac ob_pass := progress (rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackFast.fdrop_ob, ?fset_len_ob,
  ?fset_dist_ob, ?fset_op_ob, ?fpull_ob1, ?fpull2_if_ob1, ?if_ob, ?f_in_ob, ?f_out_ob, ?f_hold_ob, ?f_bits_ob, ?f_len_ob,
  ?f_dist_ob, ?f_op_ob, ?window_ok_ob, ?pull2_ok_ob).

Lemma dodist_ok_ob : forall k x s IN ON WN here f ob,
  dodist_ok x s IN ON WN k here (fset_ob f ob) = dodist_ok x s IN ON WN k here f.
Proof.
  ltac2:(KReplay.run1z (kr_t_IbFfokBkp ()) [] "#$\Up%1p%2p%3p%4p'2g0000S10g000OQ!s-$10S11g002KS12g0041S13Q!s%'g004OS14g005jS15g007>S16g007XS17g0088S18f7f6f5f4f3f8f2g009KS19f1f0O2S1:O8Q!sJ3f1O8O3i202obpB1120i211f!s1$1i224here!s4$2i232WN!s2$3i242O!s2%4i252I!s2%5i261s!s1$6i271x!s1$7S1;i281kpB0128Q11Q12Q!uU-Q14Q!uK$:hS1<Q17!tu0g00;B!tx&2!si$0!s+$1!s+$!s8%3!s+$4!s+$5!s+$6!s+$7Q10Q1;!tA>;aS1=!s4$9g00<?S1>f1g00=ZS1?f2O1O2S1@!v_%A!sN$6Q!w7$?:S1Bg00?XS1CQ1?f3O1g00@5S1DQ19!u#$!se&E!uI$7g00AQS1Fg00AoS1Gg00BLS1Hg00BjS1I!sh&DHS1Jg00DfS1KQ!s%'g00EKS1LO1O1O1S1MO1S1NO1S1OO2g00F0S1PO2O1S1QQ1B!t@+FNS1RQ1Dg00FkS1Sf0g00HJS1Tf3!tl%UO1S1VQ1HQ!tQ%Q!tL$IiS1WQ!s%&!tD&O1S1XO2S1YO2S1Z!t5$Cg00JNS1[g00JkS1\Q!sw%]Q1J!s_%2f6O2!t^%Q1RQ1[Q1V!sC$!u9$^O2Q1YO2Q1C!sA$!s^%K!tB&S1_!sf%g00LES1`n010!s#$20000O2Q!s90100!tc%Q1YQ1D!t@$4Q1Z!s/'!v#&LeS1af8Q1UO2S1bO1!tP&!s:$bO2Q1b!t61Q1U!s71S1cO1O2!t;$B!tA'!uf%g00N@S1dQ1>Q1SQ1cg00O\S1e!uU$dQ1cO1!w3$eg00Q3S1f!s9$!s_$ROS1gQ1YO1S1hO2!yV%!tk$S1iO1S1j!vG&J!w],S1kg00SjS1lQ!sK%mO2!vn'g00UES1n!s@&oQ1mO2f5!sG%!wX+eg00V`S1pQ1og00W=S1qf8O!z~$S1rQ!tE%!sU%BQ1Rg00XXS1sf8O1Q1eQ1pQ1jQ1r!sV%tO2Q1FQ!{F$Z5S1u!sM%!z[&v!wz$g00[QS1wf8f5f4g00\dS1xQ1iQ1tO2O4!w401!xS4!v9$!ta+G!zz0!|@'N!zp'yO2!tL$S1z!u5%!sR+OO2S1{!s;'[Q!{z%!st$ff0O1Q1g!sR&O1S1|O2O2S1}g00^AS1~g00_RS20f7!sF$2!wq$8f!#4h+:g00a4S22f7Q!sM%Q1}O3f0O8!u5%!uL2!s40!yt'!#3a&Q1D!#4<%23!uo'!~G,!{A%!z-$>f2!sY&O2S24Q!~G+25O1S26!ye%27!t+'[Q1\Q!sB%8!}j1S29!}m026Q!}e328Q!}X'S2:Q!}VFS2;!}Y627!}Y/!}@%25O2S2<!}T&S2=!s=&<O2S2>Q2<!}Z225!t83?!}Z;Q!}U+2?Q!}P+2?!}P'Q1f!s4$O1Q!}>32@O1S2A!ux&kQ1lQ!s9%B!}+,Q1n!s;&CQ2B!}#7Q1pQ2CQ!|u-2DQ!s|%!|u,Q!|p02AQ2D!sQ%EO2Q!|W&Q!|R'Q1xQ2@Q2E!|MT!{|%!{m:Q24O1Q!{b&2FQ2!y`$G!{O2Q!{J/2FO3S2HQ24!{NJS2IO!#=W$1Q!#<z&!{1$@Q1T!{['Jf0O2S2K!#<q'!t~$E!{q;!}u%!ww$L!{P/!s>%!#:8<!s_&!#:42!s^&!{Q&!{ND0!#9~72L!{K4!uK%MO!#9x-2MO2Q2M!su1f0!#9w12N!{CFN!{C-N!{C0N!{C9OO1S2P!{C0!s9$Q!{C2!s;$RQ2Q!{C<R!{C0SQ!s|%!{C<PQ2S!sQ%T!{C;OQ2T!{Cr19Q24f!yv$U!{M-VQ!#7s5!{J1VO3Q2U!{G:S2W!#7r3!{J8af7Q2JO2S2X!xx%Y!{EJ!u0$5!u0%ZO1S2[!x/&\!{S/Q!sB%!#Bi>2[!{S,S2^!#7}&]!{RM!uf$_!{U7\!{^,2M!{#3Q2Z!{83`!{8F`!{8-`!{80`!{89aO1S2b!{80!s9$c!{82!s;$dQ2c!{8<d!{80eQ!s|%!{8<bQ2e!sQ%f!{8;aQ2f!{8M!ykPXO2S2g!yk%h!yk?!x%A!z',<!z'%i!#6U'jf0Q2i!xCDk!xCFk!xC-k!xC0k!xC9lO1S2m!xC0!s9$n!xC2!s;$oQ2n!xC<o!xC0pQ!s|%!xC<mQ2p!sQ%q!xC;lQ2q!xCu!wT-2YO1S2r!#Fs%2O1Q1!x\$sO2S2tQ2gQ2Xi291cn01129!wQ,u!x}%v!x}Vf!xI7w!xIFw!xI-w!xI0w!xI9xO1S2y!xI0!s9$z!xI2!s;${Q2z!xI<{!xI0|Q!s|%!xI<yQ2|!sQ%}!xI;xQ2}!xI~DQ2KO1S2~Q!x:$30Q2uQ2J!x5-100S3!#Zl$32!x5Mf0!wpDf0!wo+!#@y$!wn&!sa$!wm533O1S34!wm/!s9%5!wm1!s;%6Q35!wm;36!wm/37Q!s|%!wm;34Q37!sQ%8!wm:33Q38!wmo3Q1\Q2JO1S39!s4$!#=6?!#<q,f0!#<h7!#<U&f0!#<TO!}O1!yO'!#<T+jQ!#M+&!~T/3:!#M/$!yY0;f1O2S3<O!s,$=!}zA3<!}z,3<O1S3>!}},!sj$!y66?O1S3@!y60!s9$A!y62!s;$BQ3A!y6<B!y60CQ!s|%!y6<@Q3C!sQ%D!y6;?Q3D!y6di2:1z!y;$:!y;'fQ3!v&$!y8I!#Sc'2^Q!#SAI3EQ1BQ!wvL!wn'!~/%!wh3FO1S3G!wh0!s9$H!wh2!s;$IQ3H!wh<I!wh0JQ!s|%!wh<GQ3J!sQ%K!wh;FQ3K!}xi!wc-1@O1S3L!wf?!w#Z!xi$;!{o9MO1S3N!w,0!s9$O!w,2!s;$PQ3O!w,<P!w,0QQ!s|%!w,<NQ3Q!sQ%R!w,;MQ3R!w,LS3S!t<'!#Mk<f0!#M[&3T!#M[C3T!#M[>!xBFDf!|~4!#^m&f0!v;,QQ!u18!#Wl5H!#O:=3U!t`G!#8v%V!td0!#`@9f0!y:&WQ!~n/!vq$f0!#W',!~}I!uv'!#8n03WQ!#8Q7X!#8Q$Y!#CJD3Y!#8N,Y!#>Z,Q3X!{Z9ZO1S3[!{Z0!s9$\!{Z2!s;$]Q3\!{Z<]!{Z0^Q!s|%!{Z<[Q3^!sQ%_!{Z;ZQ3_!#3aL!xcJ1!#CJ&3V!#CB%`!#CB8a!zn2!y02!#dJ,!{#%!w^?!#>A+7!xQ9b!xQ%c!x,-c!x,0b!x,9dO1S3e!x,0!s9$f!x,2!s;$gQ3f!x,<g!x,0hQ!s|%!x,<eQ3h!sQ%i!x,;dQ3i!x,t2XO1S3j!w`J!#i+53W!#BZ6!wY1000S3!#RlE19Q3k!x$%l!x$-l!x$0!#Rv83mO1S3n!x$0!s9$o!x$2!s;$pQ3o!x$<p!x$0qQ!s|%!x$<nQ3q!sQ%r!x$;mQ3r!x$rd!wE'`!s/&1RQ3j!}8&s!#Rh$!wY3!}I4tO1S3u!xj]2=!xjE!t7$v!#H<$w!xmEvf!xA$e!#8V%!xd+v!xd+S3x!xg0yO1S3z!xg0!s9${!xg2!s;$|Q3{!xg<|!xg0}Q!s|%!xg<zQ3}!sQ%~!xg;yQ3~!xgo!#m5&3t!|,&3u!vB-t!vB%gQ2sO1S4!s}%1S41O2S42f0O2S43!#SA/!x\8!wm?!#=N&44O1S45!w</!s9%6!w<1!s;%7Q46!w<;47!w</48Q!s|%!w<;45Q48!sQ%9!w<:44Q49!w<i!#WR->Q42!|n%4:!vj%;!vj^!#W>&!v\&!s5%!vX-!#L#$!s>&!vX9!sK'!v\-<!t$-!v`;!#X4%4<!sY%=!vd9f0Q4=!vc40!#Bk5!vcPxQ4:!tV+Q4;O1S4>!uF+!s7&?Q1qf7!uJ%!ts%@O!z}$!zz`9!#CZ&v!#9Q,vO1Q!#3V04Af!|>$BO1S4CO2S4D!{J-!s<$EO2O2S4F!{M-!s>$GQ4E!{M<G!wo0HQ4C!{M@CQ4H!te'!wd2f0!w\A!{AO3!u4$:O1S4I!#8VD!v|+!ur'f0!ui=f0!uh0J!uhF!#Rz$4!#Rz8!yT%AQ4KO!$8n$!#<=nl!u{$!uxN1BQ!y/'f0!#5J1AO1S4Lf0!xz<L!v80M!v8FM!sQ%N!v8AN!v8vd!y5&O!v;Q!}3,!}o%!|P+!v;$PO2S4Q!vS+4LQ4P!vL%S4R!vO/4M!#R+-!v:4f0!v9+S!v9AS!v9s7Q1wf7f4f3!#5+/4O!s/'I!#4t1O2S4TO4!s`$!#4rY!v[%UO2Q!v[$4RO2S4V!vL/Q4UO2S4W!yd>U!vQ+X!vQ&S4YQ1`!#zD3!v9Qi2;1b!v>$;!v>'!$GV-9Q22f6Q20f6O1!#Y-%2O1Q1HQ3L!$8{%2O1!#;L$S4ZO3S4[Q1@O8S4\!vRK!v&+!uw+!uP$!#>\0AQ4X!xwM!t9&!#Y2/!~O'!#;Q1!yH=;Q!$Hi%!#ZD&!up$Df1!#=@-F!$<|+!sE$OO!$<j$O1!s^$!sK$3`!sj'[Q39!#k$,5!#3l/[Q3V!#Y:$2s!|s+39!#k9$5!u16O!#YI;2s!#In+!#K2'!#K#,!sk-!#K#$!si-S4]!uW%!#Ik>4]!#<}+4]O!#OP,!sd$1Q!#FF&!uD&S4^O1S4_!#3[/!s9$`!#7,1!s;$aQ4`O2f4!#7-7a!}Y-S4bQ!s|%!|H17!|H,_Q4b!sQ%cO!$C-%Q1u!sH%P!#=C&`!~v1^Q4c!z+T!xv0!$Bb&!ta'!y5/!s8$4ZQ1~!|h&!tR$4\!z^5!#b45O2!}Y34[Q1AO!#aO-3!s:$@f0O8O6!uP-9Q4T!{m$4g00bR!s=&!s:$5O6Q4>g00clS4dQ!#GS$O6!wn$;O1g00eK!s<,4?g00fi!sM-xQ4;Q4@O2g00hG!s?$Q4@O3O6Q1>Q43!xt$g00igS4eQ42f0Q2s!sE%!#PQ$t!#Hl$fQ41!sO$kES4g!s=$Q41!sO%dQ4fO1Q4d!sT&O6Q2rg00lgS4hQ!$3X$O6!#b'%3a!s5$1Q4h!s2'6Q2~Q4hQ!$<I$!sP&:!sI$!$V0$O6Q1fQ1A!uf$nFS4i!vd%!s?&3!su$iQ3!sS+\Q2K!sS$oe!s|-!||%0Q2vQ2K!#S[0g011BS4jQ!#{r&f0O4!sZ+2tQ2hQ2Y!#TH14jQ!$%]&!sU'af7Q2YO2g012US4kf7!sC%3!sC+KO2Q!s>%J!s>'SQ1A!$?G'Q4g!uS$!s7'!wp&1:!#5@%O2Q4ef1f0!s6'!sG$!tx%!$WR/13lS4lf9O1f2Q!$Yi3Q!sA'!$Yn$epB!$WuPi2<2IH!s2$<!s+$8f0O!sN%8o").
Qed.

Lemma dolen_ok_ob : forall k x s IN ON WN here f ob,
  dolen_ok x s IN ON WN k here (fset_ob f ob) = dolen_ok x s IN ON WN k here f.
Proof.
  ltac2:(KReplay.run1z (kr_t_IbFfokBkp ()) [] "#$5Wp%1p%2p%3p'2g0000S10g000OQ!s-$10S11g002KS12g0041S13Q!s%'g004OS14g005jS15g007>S16g007XS17g014KS18f7f6f5f4f3f8f2g009KS19f1f0O2S1:O8Q!sJ3f1O8O3i202obpB1120i211f!s1$1i224here!s4$2i232WN!s2$3i242O!s2%4i252I!s2%5i261s!s1$6i271x!s1$7S1;i281kpB0128Q11Q12Q!uU-Q14Q!uK$:hS1<Q17!tu0g00;BS1=!t{&2!sl$0!s+$1!s+$!s8%3!s+$4!s+$5!s+$6!s+$7Q10Q1;!tD>;aS1>!s4$9g00<?S1?f1g00=ZS1@f2O1O2S1A!vb%B!sN$6Q17g00?:S1Cg00?XS1DQ1@f3O1g00@5S1EQ19!u#$!se&F!uL$7g00AoS1Gg00BjS1H!sX&F0S1IO2S1Jg00FNS1Kg00UES1Lf0O1f5O2!se,QS1MQ!sh%LS1NQ!sk+DHS1Og00DfS1PQ!s%'g00EKS1QO1O1O1S1RO1S1SO1S1TO2Q1IO2O1S1UQ1C!t1%Q!t+$Q!t#+Q!sz$IiS1VQ!s%&!sr&O1S1WO2S1X!sm+Y!sj'KQ1Eg015]S1Zf0g00HJS1[f3!v'%\O1S1]Q1XO2S1^!tI$Dg00JNS1_g00JkS1`Q1\!tK$!t=%2f6O2Q1DQ1XQ1_Q1]!s@$!uB$aO2O2O2g00LES1bn010!s#$20000Q!s70100Q1Cg017;S1cf6!ty$4Q1YQ1?Q1Z!s5'^g00LeS1df8Q1\O2Q1\!s|1S1eg00O\S1fQ!u$$SjS1gQ1eO1!vW$fg00Q3S1h!s9$!wc$ROS1iQ1XO1S1j!u$$1O2!ux$!t+1100S1kO2!v3$K!st$hg018MS1lf8Q1kO2S1mO1g019lS1nf8!vq%og00^AS1pg00_RS1qf7!wh%r!v9$88S1sf!|c+g013lS1tQ!s%,=!xC,ug00a4S1vf7Q!so%Q1oO3Q1mO8!w3%!xU'!y>1!z2'S!so'w!yx&S1x!uF'!sR&TO2S1y!s;'_Q!y2%!ue%f0O1Q1i!sR&O1S1zO2O2S1{Q1pg01;IS1|!uU'}O2Q18!uP,f:Q!u-%!sH$Q1{O3f0!u,%!xz4!s401!xQ01!wH&!~4'Q1E!~g'~!us'J!u2$LQ1?f2!sM&O2S2!}g&S21!sO'!|k/!|00Q1ZQ20Q!|#+22O1S23!|#%24!tP'_Q1`Q22!{u3S25!{x,23Q!{p'Q!{kDS26!t&$!{i<24Q!{d$22O2S27Q22!{g228Q!{b$Q1gQ28!{]'Q1h!s4$O1Q!{K3!sh0!tQ$9!{K1Q!{F$29O2S2:O1Q!{A+2;Q1rO2Q!z~/Q1uQ!z]/2;O3Q2:!z]3!z4%!y}:Q2!y~$!yr%2<Q1}O2S2=!yd?2<O3S2>Q2!yh;S2?!ykAS2@O!#:G$1Q!#9j&!w=$AQ1[!yx&2!#9a$2!#9a+!u7$F!z649Q20f!sX$C!z2'D!z2D!|l%!yw$E!yw/!s>%!#6m9!s\&!ywL!ytBE!yt$f0O2f0!yo3F!yo-F!yo0F!yo7!sg0!wH$G!yn8GO2S2H!yn0I!ynFIO3Q2H!ynRC!yn-JQ!#4QB2JO3Q2C!yh<K!#4UA!yh8df7Q2AO2S2L!yc%M!yc<!yJF!z%$2!z%%NO1S2O!yX&P!#4Q0N!yY=2O!yU&S2Q!u]6!un6R!y[BPf0Q2N!yU3S!yU-S!yU0S!#4F8N!tF3T!yV8TO2S2U!yV0V!yVFVO3Q2U!yV+!x;Y!uu%!wO$2BO1S2W!#<e%2O1Q1WO2S2!wT$YQ2LQ2Ai291cn01129!v6,Z!xu%[!xuK!wE<f0!w$+!~s%!w#&f0!v~E!tX$\!v~8\O2S2]!v~0^!v~F^O3Q2]!v~bZQ2Z!yM-[O1S2_!yP-!s7$`O1Q1iQ2XO1S2!#5_$1S2bO2S2c!vz%d!vzaf0!vP;e!vP8eO2S2f!vP0g!vPFgO3Q2f!vPb?Q2cQ!z3%h!us%i!us^!~#8j!uk8jO2S2k!uk0l!ukFlO3Q2k!}=hMQ1GQ2!#La'2mQ2hQ2A!|~-100S2n!v5%o!v5Uf0!up6!st%p!uo0q!uoFqO3Q2p!uoblf7Q2nO2!th%!xUU!vZ+!#7h2Q!#E1&!#4Y/r!}B,19Q2r!#9n$sO1S2t!}L-s!#E><!wP0uf1!#9n$v!vt/!#4j$!vj+w!vjFw!#Ji+!viV3Q1`Q2AO1S2x!s4$!#<zT!#<],f0!#<W1!#<D4!#Bv:!u~1!xO&8Q2uO!#=x%y!v80z!v8FzO3Q2y!v9%S2{!v<Ki2:1z!vA$:!vA'LQ1!vA$|!vA<1Kf0!#X_+!vG?25Q!#?RJ}Q!u+M!u#1hQ2ZO1S2~!xB=!#On02}!|#>!{b+!{P'!ze%!{JC30!{J%!xG830!xG&31!xG/32!xGE32O3Q31!{ZV!v>-1lf!uu%4Q2m!u^'!#<^&!#<V'2~O1Q!#<F&O2Q2!u_$!#6U1O2S33O1!w1y!x:$r!#3[H34!#3[%35!w:+f0!v{-6!v{F6O3!wk,4O2S37!wn%8!w7bAO1S39!vDQ!u?-Q1hQ37!yB0:!uEF:O3Q!u1,S3;!t4'!#MD<f0!#M>&3<!#M>C3<!#M>>!vFTEf1!y`3!#[3&!#;-$!vM7!uK8!#V242>!#O7=3=!tzU!#9/$3>!t~1~!xB<1!#5f01K!#E3%S3?!u$$!#\#+f0!#U,W!#=i93?!#=i73@!#=i/3@!#j6$!}-,3@!}-JA!#5?6!|O$AO2S3B!zt0C!ztFC!};%3B!t#$!}-'!wjVg!v0'KQ3>!#GB$3D!#NO$!v+3EO1S3F!x:K!#`:-!#B$:4!w=9G!w=%f0!w0-G!w0+S3H!w3AI!w3<IO2S3J!w30K!w3FK!w3&J!w3`7Q1cf5!uq'!#9I&3E!yz&3F!ud-E!ud$!#9NBS3L!~P&!wVKf0!v45!wa2!wD'Q1g!w<$Q!w5CMO2S3N!vs0O!vs$S3P!vvAO!vv&N!vv'S3Q!vyMi2;1b!v~$;!v~'!#4{+3f9Q1vf6Q1|f6O1!#7e%!}s&39!#kn%2O1O!#;W%RO3S3SQ1AO8S3T!vsP!{K%!u~%UQ!u9&1!#6n5f0!#4^7!y]K!u]+s!u],!vr&6Q1q!u^%!xF'7Q3LO2S3V!w_%7!u^$3S3WQ3VO8!uVQ3!s2$3P!u6%O2Q!#gUB!u&0<!t5'DQ!#z5$!#:c%O!#qE-!#[[%IO2Q1KQ2|f4!sE,!#x#,!sK$!#xO+Q!#9&'2m!s/&3D!t:'_Q2x!#K4,5O2Q1DQ2X!|{$>!#95T!}q4!s5%!#6+,!sk-S3X!|U-X!#9'/X!~;=!tD-S3Y!#4r47Q3YO2S3Z!xD-S3[Q1p!xo&!vu%!y7>3[O3Q3ZO!#gA1!w#0!#uV&!tL'!w>/!s8$3R!t@$|!t@+3TO!#@lT!tx63W!~o$V!z$$8g01<jQ1u!sJ-!z~$f0O9O6!~M33SQ1BO!#@`-3!s:$Af0O8O6!x1&9Q3L!{-%g01>Df5!s6%3O6!#=|&E!sE$1g00eK!s4'6Q2Wg00lgS3\Q!#oO$O6Q1EQ1:O1Q3\!$-%$O6!wm$B!sc$nFS3]!tL%!s?'9Q33!t'%Q3]!s2'6Q2`Q3]Q!#cq$O6Q1L!si'fi!sf-`Q2!s<%oe!tP-lf7Q2o!uC$?]f7Q2n!uC'!zj'2iQ2B!#7Z0g011BS3^Q!#[L&f0O4O6Q1?Q2d!zL$g00igS3_Q2cf0Q2X!sy%ZQ2[Q2b!t<$A8S3`!u'$Q2b!t@/YQ2M!t@1000Q3^Q!#ff&!t;'df7Q2B!ss$2Uf7!s@%!t6&1B!#s^'Q3`!u|$!s7'!sH$?Q1:!#3T%O2Q3_f1f0!s6'!sG$!t]%!xy/1tf9O1f2Q!$2n3!sA+!$2s$epB!$0wPi2<2IH!s2$<!s+$8f0O!sN%8o").
Qed.

Lemma trip_ok_ob : forall x s IN ON WN f ob, trip_ok x s IN ON WN (fset_ob f ob) = trip_ok x s IN ON WN f.
Proof. intros. rewrite !trip_ok_eq. cbv zeta. ob_rw. rewrite dolen_ok_ob. reflexivity. Qed.

(* ------------------------------------------------------------------------ *)
(** ** the back-mode loop check is inflate's on the same call, any window, any output bytes *)
(* ------------------------------------------------------------------------ *)

Lemma fE_fields2 : forall a b, fE a = fE b -> f_in a = f_in b /\ f_out a = f_out b /\ f_bits a = f_bits b.
Proof.
  intros a b E. split; [| split].
  - change (f_in (fE a) = f_in (fE b)). rewrite E. reflexivity.
  - change (f_out (fE a) = f_out (fE b)). rewrite E. reflexivity.
  - change (f_bits (fE a) = f_bits (fE b)). rewrite E. reflexivity.
Qed.

Lemma loop_rel : forall fuel x z s IN ON f g, fE f = fE g ->
  loop_ok_bk x s IN ON fuel f = loop_ok (xwin x z) s IN ON ON fuel g.
Proof.
  intros fuel x z s IN ON f g E. unfold loop_ok_bk, loop_ok. rewrite !iterZ_nat.
  generalize (Z.to_nat fuel) as n. intros n. revert f g E.
  induction n as [|n IH]; intros f g E; cbn [iterK_nat]; [reflexivity|].
  cbv beta.
  rewrite (trip_ok_agree x (xwin x z) s s IN ON ON g).
  2:{ unfold xagree. repeat split; reflexivity. }
  2:{ unfold sagree. split; [reflexivity|]. split; [reflexivity|]. intros; reflexivity. }
  rewrite (fE_eq_ob f g E), trip_ok_ob.
  destruct (trip_ok x s IN ON ON f); [| reflexivity].
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBackFast.fast_trip_rel x z s f (fset_ob f (f_ob g)) (eq_sym (fE_ob f (f_ob g)))) as SRx.
  destruct (fast_trip_bk x s f) as [f1|f1 m1 g1]; destruct (fast_trip (xwin x z) s (fset_ob f (f_ob g))) as [f2|f2 m2 g2];
    cbn [SR] in SRx; try contradiction.
  - destruct (fE_fields2 f1 f2 SRx) as (Ei & Eo & Eb). cbn [x_last x_end xwin]. rewrite Ei, Eo.
    destruct ((f_in f2 <? x_last x) && (f_out f2 <? x_end x)); [exact (IH f1 f2 SRx) |].
    unfold exit_ok. rewrite Ei, Eb. reflexivity.
  - destruct SRx as (SRf & _ & _). destruct (fE_fields2 f1 f2 SRf) as (Ei & Eo & Eb).
    unfold exit_ok. rewrite Ei, Eb. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** InffastFfOk's loop_okN with the output limit below the buffer's end *)
(* ------------------------------------------------------------------------ *)

Lemma loop_okN2 : forall (x : ffx) (s : inflate_state) (NI NO WN : Z)
  (NO32 : 0 <= NO < 2 ^ 32) (Xinb : forall i, 0 <= i < NI -> 0 <= arr_get (x_input x) i < 256)
  (Xwinb : forall i, 0 <= i < arr_len (x_window x) -> 0 <= arr_get (x_window x) i < 256)
  (Xbeg : x_beg x = 0) (Xsane : x_sane x <> 0) (Xwh : 0 <= x_whave x <= x_wsize x)
  (Xwn : 0 <= x_wnext x <= x_wsize x) (Xwlen : x_wsize x <> 0 -> arr_len (x_window x) = x_wsize x)
  (XWN : x_wsize x <> 0 -> x_wsize x <= WN) (Xws32 : x_wsize x < 2 ^ 32)
  (Xlmask : x_lmask x = Z.ones (is_lenbits s)) (Xdmask : x_dmask x = Z.ones (is_distbits s)) (extL extD : Z)
  (TL : tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true)
  (TD : tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true)
  (HextL : extL <= InffastCtx.ctab_len (is_lencode s)) (HextD : extD <= InffastCtx.ctab_len (is_distcode s))
  (Xlast : x_last x = NI - 5) (Xend : x_end x <= NO - 257),
  forall n i o h b l d op fr ob,
  0 <= b < 64 -> 0 <= h < 2 ^ b -> obytes NO ob -> 0 <= i -> i + 6 <= NI -> 0 <= o -> o < x_end x ->
  (forall h1, 0 <= h1 -> h1 mod 2 ^ b = h -> 1 <= lcons s h1 -> 8 * i - b + lcons s h1 >= -7) ->
  x_end x - o < Z.of_nat n ->
  eres (iterK_nat n (estep x s NI NO WN) (mkF i o h b l d op fr ob)) = true.
Proof.
  intros x s NI NO WN NO32 Xinb Xwinb Xbeg Xsane Xwh Xwn Xwlen XWN Xws32 Xlmask Xdmask extL extD TL TD HextL HextD
    Xlast Xend.
  induction n as [|n IH]; intros i o h b l d op fr ob Bb Hh OB Hi0 Hi6 Ho0 HoE HD M; [exfalso; cbn in M; lia|].
  assert (Ho258 : o + 258 <= NO) by lia.
  cbn [iterK_nat]. unfold estep at 1.
  rewrite (trip_ok_spec x s NI NO WN NO32 Xinb Xbeg Xsane Xwh Xwn XWN Xlmask Xdmask extL extD TL TD HextL HextD
             i o h b l d op fr ob Bb Hh Hi0 Hi6 Ho0 Ho258).
  destruct (trip_spec x s NI NO NO32 Xinb Xwinb Xbeg Xsane Xwh Xwn Xwlen Xws32 Xlmask Xdmask extL extD TL TD
              i o h b l d op fr ob Bb Hh OB Hi0 Hi6 Ho0 Ho258) as (h1 & H1 & M1 & L1 & _ & P).
  specialize (HD h1 H1 M1 L1).
  destruct (fast_trip x s (mkF i o h b l d op fr ob)) as [f'|f' md msg].
  - unfold TPOST in P. cbn [fsf] in P. destruct P as (B' & OB' & O' & I' & C' & CO). unfold FB in B'.
    rewrite Xlast.
    destruct (Z.ltb_spec (f_in f') (NI - 5)) as [CI|CI]; destruct (Z.ltb_spec (f_out f') (x_end x)) as [CO'|CO'];
      cbn [andb eres].
    + destruct f' as [i' o' h' b' l' d' op' fr' ob']. cbn [f_in f_out f_hold f_bits f_ob] in *.
      apply IH; [lia | lia | exact OB' | lia | lia | lia | lia | intros; lia |
                 replace (Z.of_nat (S n)) with (Z.of_nat n + 1) in M by lia; lia].
    + apply exit_ok_of; lia.
    + apply exit_ok_of; lia.
    + apply exit_ok_of; lia.
  - cbn [eres]. unfold TPOST in P. cbn [fsf] in P. destruct P as (B' & OB' & O' & I' & C' & _). unfold FB in B'.
    apply exit_ok_of; lia.
Qed.

(* ------------------------------------------------------------------------ *)
(** ** FFOK_BK *)
(* ------------------------------------------------------------------------ *)

(**           's        statement with two premises more (both [bk_finv] conjuncts): the input bytes are bytes, and
    [wnext <= wsize] (in place of [wnext < 2 ^ 31]); and [sane <> 0] in place of [sane = 1] (                 ) *)
Definition ffok_bk_stmt2 : Prop := forall (w : iw) (WN : Z),
  (exists extL, tab_ok LENS (fun i => cat (is_codes (w_s w)) (is_lencode (w_s w)) i) (is_lenbits (w_s w)) extL = true
                /\ extL <= cext (is_lencode (w_s w))) ->
  (exists extD, tab_ok DISTS (fun i => cat (is_codes (w_s w)) (is_distcode (w_s w)) i) (is_distbits (w_s w)) extD = true
                /\ extD <= cext (is_distcode (w_s w))) ->
  0 <= ir_bits (w_r w) < 8 -> 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) ->
  arr_len (ic_input (w_c w)) = ir_next (w_r w) + ir_have (w_r w) -> 0 <= ir_next (w_r w) ->
  (forall j, 0 <= j < ir_next (w_r w) + ir_have (w_r w) -> 0 <= arr_get (ic_input (w_c w)) j < 256) ->
  6 <= ir_have (w_r w) < 2 ^ 31 -> 258 <= ir_left (w_r w) ->
  arr_len (is_window (w_s w)) = WN -> WN < 2 ^ 31 ->
  0 <= ir_put (w_r w) -> ir_put (w_r w) + ir_left (w_r w) = is_wsize (w_s w) -> is_wsize (w_s w) <= WN ->
  0 <= is_whave (w_s w) <= is_wsize (w_s w) -> 0 <= is_wnext (w_s w) <= is_wsize (w_s w) -> is_sane (w_s w) <> 0 ->
  ff_ok_bk (lf_s w) (ib_normc (lf_c w)) (lf_r w) = true /\ ir_put (w_r (back_fast w)) <= is_wsize (w_s w).

Theorem ffok_bk : ffok_bk_stmt2.
Proof.
  intros [s c r] WN (extL & TL & HL) (extD & TD & HD) Hbt Hhd Hlen Hnx Hin Hhv Hlf Hwl HWN Hpt Hpl Hws Hwh Hwn Hsn.
  cbn [w_s w_c w_r] in *.
  destruct (tab_ok_root _ _ _ _ TL) as (RL & _). destruct (tab_ok_root _ _ _ _ TD) as (RD & _).
  assert (TL' : tab_ok LENS (fun i => code_at s (is_lencode s) i) (is_lenbits s) extL = true)
    by (apply (tab_ok_ext LENS (cat (is_codes s) (is_lencode s))); [intros i _; apply code_at_cat | exact TL]).
  assert (TD' : tab_ok DISTS (fun i => code_at s (is_distcode s) i) (is_distbits s) extD = true)
    by (apply (tab_ok_ext DISTS (cat (is_codes s) (is_distcode s))); [intros i _; apply code_at_cat | exact TD]).
  assert (P3132 : 2 ^ 31 < 2 ^ 32) by (apply Z.pow_lt_mono_r; lia).
  split.
  2:{ pose proof (back_fast_mu s c r ltac:(lia) Hlf Hnx Hpt Hpl ltac:(lia) Hwh Hwn ltac:(lia) Hbt Hhd Hin
                    ltac:(lia) ltac:(lia) (ex_intro _ extL TL') (ex_intro _ extD TD')) as BF.
      cbv zeta in BF. destruct BF as (_ & _ & _ & _ & _ & _ & M7 & M8 & M9 & _). lia. }
  (* the call's records *)
  set (S1 := lf_s (mkW s c r)). set (C1 := ib_normc (lf_c (mkW s c r))). set (R1 := lf_r (mkW s c r)).
  assert (TL1 : tab_ok LENS (fun i => code_at S1 (is_lencode S1) i) (is_lenbits S1) extL = true)
    by (unfold S1, lf_s; cbn [w_s w_r]; exact TL').   (*                    lf_s has no whave test at 1.4 *)
  assert (TD1 : tab_ok DISTS (fun i => code_at S1 (is_distcode S1) i) (is_distbits S1) extD = true)
    by (unfold S1, lf_s; cbn [w_s w_r]; exact TD').
  assert (ES : is_wsize S1 = is_wsize s /\ is_wnext S1 = is_wnext s /\ is_sane S1 = is_sane s
               /\ is_lenbits S1 = is_lenbits s /\ is_distbits S1 = is_distbits s /\ is_lencode S1 = is_lencode s
               /\ is_distcode S1 = is_distcode s /\ is_window S1 = is_window s /\ is_hold S1 = ir_hold r
               /\ is_bits S1 = ir_bits r /\ 0 <= is_whave S1 <= is_wsize s).
  { unfold S1, lf_s. cbn [w_s w_r].
    cbn [is_wsize is_wnext is_sane is_lenbits is_distbits is_lencode is_distcode is_window is_hold is_bits is_whave
           iset_whave iset_bits iset_hold] in *; repeat split; try reflexivity; lia. }
  destruct ES as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  assert (EC : ic_next_in C1 = 0 /\ ic_avail_in C1 = ir_have r /\ ic_next_out C1 = ir_put r
               /\ ic_avail_out C1 = ir_left r /\ arr_len (ic_input C1) = ir_have r /\ ic_outbuf C1 = is_window S1
               /\ (forall j, arr_get (ic_input C1) j = arr_get (ic_input c) (j + ir_next r))).
  { unfold C1, ib_normc, lf_c. cbn [w_s w_c w_r ic_next_in ic_avail_in ic_next_out ic_avail_out ic_input ic_outbuf
                                     icset_next_in icset_input icset_avail_out icset_next_out icset_outbuf icset_avail_in
                                     ir_next ir_have ir_put ir_left].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite arr_len_init; lia|]. split; [reflexivity|]. intros j. rewrite arr_get_init. reflexivity. }
  destruct EC as (C1a & C1b & C1c & C1d & C1e & C1f & C1g).
  assert (ER : ir_out R1 = is_wsize s) by (unfold R1, lf_r; cbn [irset_out ir_out]; exact E1).
  clearbody S1 C1 R1.
  unfold ff_ok_bk.
  rewrite (loop_rel _ _ (arr_make (is_wsize s) 0) _ _ _ _ (fset_ob (InffastCtx.ff0_of S1 C1) (arr_make WN 0))
             (eq_sym (fE_ob _ _))).
  rewrite loop_ok_eq.
  rewrite C1f, E8, Hwl, C1e.
  change (fset_ob (InffastCtx.ff0_of S1 C1) (arr_make WN 0))
    with (mkF (ic_next_in C1) (ic_next_out C1) (is_hold S1) (is_bits S1) 0 0 0 (FOut 0) (arr_make WN 0)).
  rewrite C1a, C1b, C1c, C1d, E9, E10.
  set (X := xwin (InffastCtx.ffx_of S1 C1 R1) (arr_make (is_wsize s) 0)).
  assert (EX : x_input X = ic_input C1 /\ x_last X = 0 + wrap32 (ir_have r - 5)
               /\ x_beg X = ir_put r - wrap32 (is_wsize s - ir_left r) /\ x_end X = ir_put r + wrap32 (ir_left r - 257)
               /\ x_wsize X = is_wsize s /\ x_whave X = is_whave S1 /\ x_wnext X = is_wnext s
               /\ x_window X = arr_make (is_wsize s) 0 /\ x_lmask X = zmask (is_lenbits s)
               /\ x_dmask X = zmask (is_distbits s) /\ x_sane X = is_sane s).
  { unfold X, xwin, InffastCtx.ffx_of. cbn [x_input x_last x_beg x_end x_wsize x_whave x_wnext x_window x_lmask x_dmask x_sane].
    rewrite C1a, C1b, C1c, C1d, ER, E1, E2, E3, E4, E5. repeat split; reflexivity. }
  destruct EX as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11).
  rewrite (wrap32_id (ir_have r - 5)) in X2 by lia. rewrite (wrap32_id (ir_left r - 257)) in X4 by lia.
  replace (is_wsize s - ir_left r) with (ir_put r) in X3 by lia. rewrite (wrap32_id (ir_put r)) in X3 by lia.
  clearbody X.
  apply (loop_okN2 X S1 (ir_have r) WN WN ltac:(lia)
           ltac:(intros i Hi; rewrite X1, C1g; apply Hin; lia)
           ltac:(intros i _; rewrite X8, arr_get_make; lia)
           ltac:(rewrite X3; lia) ltac:(rewrite X11; lia) ltac:(rewrite X6, X5; lia) ltac:(rewrite X7, X5; lia)
           ltac:(intros _; rewrite X8, X5; apply arr_len_make) ltac:(intros _; rewrite X5; lia) ltac:(rewrite X5; lia)
           ltac:(rewrite X9, E4, zmask_ones by lia; f_equal; lia) ltac:(rewrite X10, E5, zmask_ones by lia; f_equal; lia)
           extL extD TL1 TD1
           ltac:(rewrite ctab_len_cext, E6; exact HL) ltac:(rewrite ctab_len_cext, E7; exact HD)
           ltac:(rewrite X2; lia) ltac:(rewrite X4; lia)).
  - lia.
  - exact Hhd.
  - split; [apply arr_len_make | intros i _; rewrite arr_get_make; lia].
  - lia.
  - lia.
  - exact Hpt.
  - rewrite X4. lia.
  - intros h1 _ _ L1. lia.
  - rewrite Z2Nat.id by lia. rewrite X4. lia.
Qed.
