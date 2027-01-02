(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ISLayout.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InffastSafe.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateInit1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateCalleeSpec.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateArmLib2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateArmLib3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_HCRC.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_NAME.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_EXTRA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_HDR.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_FLAGS.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateOkb.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateA_LEN2 () := KReplay.lz_vm "##enI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z;InflateFast3ffx00!t2u<!t2&State=i!s3%_state00!v1,7Numbers7BinNums1Z!t[w!ug2s!tP/!w<26option!sH45Logic2eq!tn~!tn$5fstep00C!t4~st6dodistK!uA~!uA+2C!yt~ate3BADK!|s@1C!x;76eq!|n$!sB74True!xs:5False00K!s_=!t?99!s_$_ind!t}A2!~r<4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4land!wP~tate7code_opK!~>?2!sD=8positive!sKI3!t6@1!~B<4bool00!vf=ltb!vHu6ZIface6wrap32!tK=sub!~Z~!}M$_out!t2~!t2$drop!t2~ast9fset_dis!uB~Fast6f_bits!|J~tate9!|J$!t7~!t7'8!t7$val!|qG1!y=~!y=$pull!{r=add!xJ~!xJ%!yW~!yW,hol!u@~!vi$zmask!t2~ast5x_beg!#:<<and!#4j~ast7x_whave!ww~ast6x_san!t3~!uA$fset!#;s/!#Ea9!}:~FastTMSG_ff_invalid!{v$ance_too_far_back!#DW~!#DW'!u_~Fast9copy_tail!t6~ast;!t6$while3!{t~!{t&nex!#4m~ast4f_!#=a~!#=a+from!z#~!}&$romptr!z%~!z%$7x_wsiz!#3H~!#CO$len!u@~ast7!{3$!xn~!xn$8!xn$len!xm~!xm/2!uE~ast8!vS$do!~]v!#N-5at!t5~tate;is_distcod!{8~FastL!#:&:!tI$!#SZ67f_equal!yO~!#[{&1!#6e~st4f_i!~'~F!#E_$from!#8}~!#8}$b!#Xj72eq!#=z~!#9?+hold!#Js;6shiftr".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma iterZ_inv : forall {A B} (P : B -> Prop) n (step : A -> A + B) dflt,
  (forall a b, step a = inr b -> P b) -> (forall a, P (dflt a)) -> forall a, P (iterZ n step dflt a).
Proof.
  intros A B P n step dflt Hs Hd.
  assert (G : forall k a, P (match iterK_nat k step a with inl a' => dflt a' | inr b => b end)).
  { induction k as [|k IH]; intros a; cbn [iterK_nat]; [apply Hd|].
    destruct (step a) as [a'|b] eqn:E; [apply IH | exact (Hs _ _ E)]. }
  intros a. rewrite iterZ_nat. apply G.
Qed.

Lemma dodist_break : forall k x s here f f' md mg, dodist k x s here f = FBreak f' md mg -> md = BAD.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefInflateA_LEN2 ()) [] "#$Yep%1p%2p%3p%4p'2g0000S10g000OQ!s-$10S11g002TS12g004CS13g004aS14Q14Q!s4$6ES15Q13O1g006gS16g007AS17g008gS18f7f6f5f4f3O5g00:LS19f2f1f0O3S1:O3Q16Q13f2g00<2S1;O3pB1000i202mgpB1120i212md!s2$1i222f'!s2$2i231f!s1$3i244here!s4$4i251s!s1$5i261x!s1$6S1<i271kpB0127Q11Q12Q13Q!uG'Q!uB&!ta$7Q18g00=US1=!u9,Q1:O3g00>4S1>!sK%Q1=!u['O5!s9$7p-0f0g00>Pg00>lS1?i284modei293msgn0112300021012330123128129i2:1e!to$:S1@g00?IS1AQ19f3f2f1O3f0O6Q1?g00?eS1B!v]&3Q1;!sB$2i2;2H0pB212;i2<1H!ss$<!s+$0!s+$1!s+$2!s+$3!s+$4!s+$5!s+$6Q10Q1<!v<I@Df8O1!v=5@cS1Cg00AAS1Dg00A^S1Eg00B<S1Ff5!yE$CcS1Gg00DAS1HQ!s%'g00DfS1IO1O1O1S1JO1S1KO1O2g00EKS1LO2!se$EiS1MQ1M!t]'MQ17f0!s-%g00FIS1Ng00FfS1Og00HFS1Pg00HcS1Qg00JGS1Rg00KkS1S!s\$4Q!sW$MSS1TQ1SQ1Rf6g00O8S1Uf7O1O2S1Vg00PaS1W!s7'XO1Q1EQ1Ff7O1Q!uF$RIS1YQ!s%&!u>+ZO1S1[O2S1\O2!t>+Q1Tg00RnS1]f9Q1XO2S1^O1Q!sK%!s:$^O2Q1^n010!s#$20000Q1X!s7-100S1_Q!u]$TRS1`g00ToS1aQ1_!tm&Og00VTS1b!s9$!v^$X9S1cQ1\O1O2O2O1O2!tD$S1dO1S1eg00Y]S1ff9!sG$1S1gQ1aQ!sD%hO2S1i!w2+[AS1j!v\%[_S1kf9O1Q1OQ1PQ1hQ1g!sf%lO2Q1CQ!x~$]ES1m!sM%L!tK'9g00^jS1nQ1dQ1lO2S1oQ1;g00`PS1p!#3w$a2O2S1q!y{$c5S1rg00d[S1sf9g00fCS1tf9!v}'Dg00gmS1u!t8+!xW/iSS1vg00k6S1wQ1og00l^S1xQ!y>$nFS1y!s^%vQ1oO1S1z!tx%S1{O1S1|g00olS1}Q!s6%~O2Q1wg011PS20f9g0136S21Q1{!v&'~Q1|!sj%O2S22g014]S23!sB$QQ22O1Q1a!s-$!v2'{!xU01!yN-!uJ&z!yc0vQ1nQ!uC$Q!u>$Q1`Q!u<'!sW$O2Q!u=+24!tf'vQ24!sI-!sD%5O1S26Q1}Q!s1%7!t80!tM&}Q1wQ20f9Q21Q25!sw&27Q26!u_'!tX$L!sz%8!tP%!sY,1nQ28!tG+S29!ta'}Q2!wB&2!tb+O2S2:Q!vN,:!vN&:!vN+28!vN225!v_<v!vG1!vn,!tX%;O1S2<!tW$!s1$=!u/12;!ub'=Q2<!tn,>!tn->!tn&>!tn,;!t]1!s4?!}L%!u53rQ!{Q%16ES2?f9!u;$d!tC'eQ1h!tZ'!sd7MQ17Q1D!#4`/!#6x&K!#4X%2@O2!|:$S2AQ18f;f9f8g017lS2B!s0$9SS2Cf8O1!yu$W!sn%EQ1bQ1VO1Q1c!t'&!tV&3Q1VO5Q19Q1VQ1;Q!~%&1;>O2S2DO3!#520!u&39!#9R%3!#>i'5Q!#>d%12<f0!#8N-!xG$!yW%QQ1RQ!#8$,Q!#7{'5Q1Uf6!xT%EQ1W!s2'F!u=&Ff6O1Q1[O2S2G!#7R0Q1]f8Q2FO2S2HO1Q!sF%!s:$HO2Q2H!#7M12F!#7M12I!tn$`!y-$I!t?&OQ1b!s4$!v[%2GO!#79+2GO2S2JO1S2KQ1ff!|P$O1S2L!si$!s?$M!ts&7Q1j!tv$k!wc%!z^%MQ2L!sY%N!#7#&Q1m!sH%!#6z+!}@$JQ2NO2S2O!wm$qO3!z-&8Q1tf8!#6T'Q1u!se+!|_32O!|_'y!sJ%vQ2OO1S2P!|g'QO1S2R!|g$!s1$S!|g+8!|g$Q!u/'SQ2R!|g,T!|g-T!|g&T!|g,Q!#6#=8O1Q2P!#6#7!t},`!u$+!sW$O2Q!u%,U!#6#,U!sI-!sD%VO1S2W!uG$!s1$X!#6#1!s{$}!uZ0V!uZ'XQ2WO!#6#5YO1!v511nQ2Y!tG+S2Z!#6#,Z!w-&ZO!#6#,[!vN-[!vN&[!vN,Y!#6#2V!#6#@!vG,!vn,!tX%\O1S2]!tW$!s1$^!x>2\!ub'^Q2]!tn,_!tn-_!tn&_!tn,\!#6#g8Q2?f8!t]$J!t>&2KQ2MO!#5z=9f4f3f2O3S2`O3Q!#@u%!#E=7!|~,;!|~+1a!#4#;8Q1U!#;/&aQ1W!s2'b!#4#'9!#4#'c!#4#4;Q2bO2S2dO1Q!sF%!s:$dO2Q2d!#4#2b!#4#2e!#4#,e!#4#/e!#4#'cO!#4#,cO2S2fO1S2g!#6R+!s7%hQ1ff;!z++1S2i!#3a-;!#3a,S2j!#3d&fQ2iO2S2k!#3d1;Q1tf;!#3d/;!#3d:k!#3d+;!{\&kO1S2l!t<'mO1S2n!zL$!s1$o!zL+;!zL$m!zL'oQ2n!zL,p!zL-p!zL&p!zL,m!#3d=;O1Q2l!#3d8k!#3d/!u$$!sW$O2Q!u%,q!#3d,q!sI-!sD%rO1S2s!uG$!s1$t!#3d1;!#3d-!uZ%r!uZ'tQ2sO!#3d5uO1!v511nQ2u!tG+S2v!#3d,v!w-&vO!#3d,w!vN-w!vN&w!vN,u!#3d2r!#3dA!vG+!vn,!tX%xO1S2y!tW$!s1$z!x>2x!ub'zQ2y!tn,{!tn-{!tn&{!tn,x!#3dg;Q2?f;!t]$f!#3d&hQ2gO!#3d,S2|!#3g47f6f5O3S2}!#@b'7Q1;O3S2~!#@e8!#3n&:!#3nF7Q1U!#8v%30Q1W!s2'1!#3n'8!#3n&32!#3n4:Q3!sU$3O1Q!sF%!s:$3O2Q3!#C21Q3!v810S34!#3n+34!#3n-34!#3n&3!v>'1O2!t0$S35O1S36!#3n+!s7%7Q1ff!#IT'O1S38!#3n-:O!#@Q335Q38O2S39!#3k1:Q1tf:!#3k/:!#3k939!#3k+!sJ$vQ39O1S3:!zS&3;O1S3<Q1}Q!s1%!#J:+:Q21Q3!#J:&3=Q3!#J:+3!#J:,3!#J:%3!#J:+3;!#3k=:O1Q3:!#3k7!t},`!u$+!sW$O2Q!u%,?!#3k+3?!sI-!sD%@O1S3A!uG$!s1$B!#3k1:!#3k-!uZ%@!uZ'BQ3AO!#3k43CO1!v511nQ3C!tG+S3D!#3k+3D!w-&D!x[+2S3E!vN-E!vN&E!vN,C!vN23@!#3k@!vG,!vn,!tX%FO1S3G!tW$!s1$H!x>2F!ub'HQ3G!tn,I!tn-I!tn&I!tn,F!#3kb9!#b3%3S3JO3Q2j!uH$!#?p3!{_$!~j;:Q1U!#7|%3KQ1W!s2'L!~j+;!~j+M!~j5=Q3LO2S3NO1Q!sF%!s:$NO2S3OQ3N!~m3L!~m3P!~m-P!~m0P!~m+MO1S3Q!~p,MO2S3R!#5>+3RO1!~y-!s4$ff=!yA+!uG$S!~O'S3T!~R&=Q1tf=!~R0=!~R;S!~R,=!zJ&SO1S3U!t-'VO1S3W!y:$!s1$X!y:+=!y:$!#II&3XQ3!#II'S3Y!y:-Y!y:&Y!y:,!#HD<!tz%3U!~R9S!~R0!u$$!sW$O2Q!u%,Z!~R-Z!sI-!sD%[O1S3\!uG$!s1$]!~R2=!~R/!uZ%[!uZ']Q3\!~R7^O1!v511nQ3^!tG+S3_!~R-_!w-&!#Il'O2S3`!vN-`!vN&`!vN,^!~R3[!~RB!vG+!vn,!tX%aO1S3b!tW$!s1$c!x>2a!ub'cQ3b!tn,d!tn-d!tn&d!tn,a!~RSS3e!~U59f8f7O3S3f!#>^'9!#>^$3g!#>^2!~\@9Q1U!#6m&hQ1W!s2'i!~\+:!~\+j!~\5<Q3iO2S3kO1Q!sF%!s:$kO2Q3k!~Y3i!~Y3l!~Y-l!~Y0l!~Y+j!vv%!v[%jO2S3m!~V-m!~V0!s4$ff<O!~V0n!#>#+!vU$f6O3S3oO3g01=9S3p!vD$4!#qN$Q14f0g01=VS3qg01?:S3r!v\<<Q1U!|c&1W!{$'s!vY+=!vY+t!vY5?Q3sO2S3uO1Q!sF%!s:$uO2Q3u!vY3s!vY3v!vY-v!vY0v!vY+t!vY/tO2S3wO1!vG$wO1S3x!sU$!s9$T!s-&}!s-&a!sI&y!{I'!s/+xQ1ff?!w#,S3zg01@]S3{!sZ$g01BBS3|!s3$O9f2!#tv,1!#tv0!#tq$Q3TQ3f!#ta$6!v?$!zk5!xO%T!zI%!#:K%O1S3}Q!#:01!v1$3}Q1GQ1JO1S3~O2!#:6&!#:+G40!vv,40!vv/40!vv$!#9|&S4!#:#&!tm&4!zG-!s`%!#9w1f9O3Q!z'&3!z''3f0!t{$Y!#u4'!s2'!s++YQ1Z!#eO$!s$3f1!#xs<!#xn%42!~^B;Q1U!|?%Q1W!s/%S43!{$+<!{$'44!{$5>Q43O2S45O1Q!sF%!s:$5O2Q45!w0243!w036!w0-6!w006!{$'44!{$-44O2S47!~[,47O!w:/!s4$ff>!w:/!~X/:f9f8O3f1!z$&3Q1;!wZ/!#zY&7!s4-f0Q1qf0!w,C!#Jy&wQ3z!tC1;f:f9O3f2!tC&!t3'q!tH$!s81!$$x'Q1;f<!s3&!{v@?!{v%@!{v&48!w|&@!w|+9!|,548Q!{}&!sD%]fB!s'&!y#$?!sx+S4:Q1W!s2';O2S4<O2Q4<!xI3;!xI3=!xI-=!xI0=!xI+9!xI'S4>O2!tZ&!|X%>!xD-!se$ffB!|X0>O3Q1>!vZ-!$#_2!{Y@AQ1U!sw%S4?Q1W!s2'@!{\+B!v^+A!{\5DQ4@O2S4BO1Q!sF%!s:$BO2Q4B!v93@!v93C!v9-C!v90C!v9+A!{\/AO2S4D!{\-D!{\0!s4$ffD!{\7S4EQ19f@f?f0!#p',@!#p',!$'z$!vUH@Q1Uf!ti$S4FQ1W!s2'G!vU+A!vU+H!vU5CQ4GO2S4IO1Q!sF%!s:$IO2Q4I!vU3G!vU3J!vU-J!vU0J!vU+H!vU/HO2S4K!vU-K!vU0!s4$ffCO!#339?f>!s2$!z#&3!sB$3!vFHBQ1U!t#%Q1W!s/%S4!#Mc+C!vC+!#Mc5EQ4LO2S4NO1Q!sF%!s:$NO2S4OQ4!#:]24!#:]3!#Mc,4!#Mc/4!#Mc'4MO1S4!#Mc+4MO2S4!#Mc,4!#Mc/!s4%ffE!yx9SQ19fAf0!vL+!yy$1!#Eb$4T!y|-!}S'!zS&!si'!w$&!#5>?!}F$!vs&O1S4UQ4!#>654U!#5/'MO2Q!vOIV!vO-V!vO0V!vO$!vG'S4W!vJ&!te&4W!vB-V!vB6S4X!tm$!yIFCQ1U!}y%Q1W!s/%S4Y!yI+D!yI+Z!yI5FQ4YO2S4[O1Q!sF%!s:$[O2Q4[!uu3Y!uu3\!uu-\!uu0\!yF+!#s;$!yC&ZO2S4]!yC-]!yC0!s4$ffFO!|f:0!xe/!#;2%!yB&^!yB-2!yB'SQ19Q4X!s\,g01Ce!s^%O2S4_!$9q$fAf2f0O7!s4&?!s40=f2f6!s4$000!s+/f0O1!$:d$!s07!sd%!x-'rQ1sf<Q1tf<!wH'DQ1u!#AW$!#V,6n!#V,+!sJ$vQ3nO1S4`!y4'aO1S4bQ1}Q!s1%!#Pm+<Q21Q4!#Pm&4cQ4!#Pm+4!#Pm,4!#Pm%4!#Pm+4!#Pm1!te-!tz%4`O!#V,7n!#V,/!u$$u!#DF%!u%,e!xX'vQ4e!sI-!sD%fO1S4g!uG$!s1$h!t80!vI&}!uZ0f!uZ'hQ4!#j3'!#V,,4i!yW%!sY,1nQ4i!tG+S4j!ta'}Q4j!w-%4j!z<+2S4k!vN-k!vN&k!vN,!#QJ01Q4f!v_<!xF2!vn,!tX%lO1S4m!tW$!s1$n!x>2l!ub'nQ4m!tn,o!tn-o!tn&o!tn,l!t]1!s4?!}[%Q3o!#6Q%7Q3eQ1@Q1A!#Mw'?Q1BQ3gf0O2!{K/i2=1bn0112=01!ss%f1!{n&=!{n6:Q2?f:!v,$5!u5&37Q3!$77'!tV%J!tV+2|!tV&2}!tV-2~!tV3!tQI!$3i06O1Q!$3W'Q18f:f8f7Q2Bf7Q2C!$3@$`!$1:%!sY$bQ2EO!$3J&6O!$3J+2E!$3J$2EQ1;Q!$3=4Q2`O3Q2A!tP$!#e:38f=f;f:Q2Bf:Q2C!#Qb$`!#}Z%!tG'a!tG+9!tG,S4pQ2a!tJ&a!tJ'S4q!tM3}O3Q!#r]48f<f:f9Q2Bf9Q2C!t=%`!#r3%!tG&30!tG+8!uh-30O5!wn$f<!u2$!tW$!$K0%0O8!w=19Q30!tk'!xK%!#Y05Q3qQ3rg01D?f:g01EgQ1b!#Tf02S4rO1!{V$!s-$b!s-%3}!|I$r!{i&r!~&&!sA${!s-&|!s-$!#VTG4q!z'+6Q14!uN$!#T--!#Rw$3h!uH,o!#P$07!#P$C2D!#P$H3K!t3,f!#Op22D!t8$!s818!#Op-:!#Op+Rf=Q1U!#RA$!#P0$!#Ls+2D!#Ls44:!yd,sQ19f>f=!#J%/>!#J%>Rf>Q1U!#[3$!u8+19f=f<!s2$!#GB:4F!tD,t!#Gs$0!sW'!#D@8!tj%!s\'!#D@'4F!#Aw/4?!tT/0!sU-!#>z8tQ4tO3Q!#>b'!#>T4!s4,;!#>b^!#4e@!sDA!w<%!v,%!u5%!s+$!$S;5i2>2I!$Sq$>!s+$7f0O!sH%7o").
Qed.

Lemma dolen_break : forall k x s here f f' md mg, dolen k x s here f = FBreak f' md mg -> md = TYPE \/ md = BAD.
Proof.
  induction k as [|k IH]; intros x s here f f' md mg H; [discriminate H|].
  cbn [dolen] in H. cbv zeta in H.
  destruct (code_op here =? 0); [discriminate H|].
  destruct (negb (Z.land (code_op here) 16 =? 0)); [right; exact (dodist_break _ _ _ _ _ _ _ _ H)|].
  destruct (Z.land (code_op here) 64 =? 0); [exact (IH _ _ _ _ _ _ _ H)|].
  destruct (negb (Z.land (code_op here) 32 =? 0)); injection H; intros; subst; [left | right]; reflexivity.
Qed.

(* [comment removed for export] *)
Definition lf_loop (s : inflate_state) (c : icall) (r : iregs) : ffs * option (Z * option Z) :=
  iterZ (8 * ic_avail_in c + ic_avail_out c + 80)
    (fun f => match fast_trip (ffx_of s c r) s f with
              | FCont f' => if (f_in f' <? x_last (ffx_of s c r)) && (f_out f' <? x_end (ffx_of s c r)) then inl f'
                            else inr (f', None)
              | FBreak f' mode msg => inr (f', Some (mode, msg))
              end)
    (fun f => (f, None)) (ff0_of s c).
Definition lf_fin (f : ffs) : ffs :=
  let len := Z.shiftr (f_bits f) 3 in
  let f := fset_in f (f_in f - len) in
  let f := fset_bits f (wrap32 (f_bits f - Z.shiftl len 3)) in
  fset_hold f (Z.land (f_hold f) (zmask (f_bits f))).
Definition lf_post (s : inflate_state) (c : icall) (r : iregs) (x : ffx) (f : ffs) (mm : option (Z * option Z)) : iw :=
  let c := icset_outbuf c (f_ob f) in
  let c := icset_next_in c (f_in f) in
  let c := icset_next_out c (f_out f) in
  let c := icset_avail_in c (wrap32 (if f_in f <? x_last x then 5 + (x_last x - f_in f) else 5 - (f_in f - x_last x))) in
  let c := icset_avail_out c (wrap32 (if f_out f <? x_end x then 257 + (x_end x - f_out f) else 257 - (f_out f - x_end x))) in
  let s := iset_hold s (f_hold f) in
  let s := iset_bits s (f_bits f) in
  let '(s, c) := match mm with
                 | Some (mode, Some msg) => (iset_mode s mode, icset_msg c msg)
                 | Some (mode, None) => (iset_mode s mode, c)
                 | None => (s, c)
                 end in
  mkW s c r.
Lemma lf_eq : forall s c r, inflate_fast (mkW s c r) = let '(f, mm) := lf_loop s c r in lf_post s c r (ffx_of s c r) (lf_fin f) mm.
Proof. intros. reflexivity. Qed.

Lemma lf_loop_mode : forall s c r, match snd (lf_loop s c r) with Some (md, _) => md = TYPE \/ md = BAD | None => True end.
Proof.
  intros s c r. unfold lf_loop.
  apply (iterZ_inv (fun p : ffs * option (Z * option Z) => match snd p with Some (md, _) => md = TYPE \/ md = BAD | None => True end)).
  - intros a b H. destruct (fast_trip (ffx_of s c r) s a) as [f'|f' mode msg] eqn:E.
    + destruct (_ && _); [discriminate H|]. injection H as <-. exact I.
    + injection H as <-. cbn [snd]. unfold fast_trip in E. exact (dolen_break _ _ _ _ _ _ _ _ E).
  - intros a. exact I.
Qed.

(* [comment removed for export] *)
Lemma lf_shape : forall s c r,
  exists fh fb (om : option Z) ob fi fo ai ao (omsg : option Z),
    (om = None \/ om = Some TYPE \/ om = Some BAD)
    /\ w_s (inflate_fast (mkW s c r)) = match om with Some md => iset_mode (iset_bits (iset_hold s fh) fb) md | None => iset_bits (iset_hold s fh) fb end
    /\ w_r (inflate_fast (mkW s c r)) = r
    /\ w_c (inflate_fast (mkW s c r)) =
         let c1 := icset_avail_out (icset_avail_in (icset_next_out (icset_next_in (icset_outbuf c ob) fi) fo) ai) ao in
         match omsg with Some mg => icset_msg c1 mg | None => c1 end.
Proof.
  intros s c r. pose proof (lf_loop_mode s c r) as X. rewrite lf_eq. destruct (lf_loop s c r) as [f mm]. cbn [snd] in X.
  unfold lf_post.
  set (ai := wrap32 (if f_in (lf_fin f) <? x_last (ffx_of s c r) then 5 + (x_last (ffx_of s c r) - f_in (lf_fin f)) else 5 - (f_in (lf_fin f) - x_last (ffx_of s c r)))).
  set (ao := wrap32 (if f_out (lf_fin f) <? x_end (ffx_of s c r) then 257 + (x_end (ffx_of s c r) - f_out (lf_fin f)) else 257 - (f_out (lf_fin f) - x_end (ffx_of s c r)))).
  destruct mm as [[md mg]|].
  - exists (f_hold (lf_fin f)), (f_bits (lf_fin f)), (Some md), (f_ob (lf_fin f)), (f_in (lf_fin f)), (f_out (lf_fin f)), ai, ao, mg.
    split; [destruct X as [-> | ->]; [right; left | right; right]; reflexivity|].
    destruct mg as [mg|]; cbn [w_s w_r w_c]; (split; [reflexivity|]); (split; [reflexivity|]); destruct c; reflexivity.
  - exists (f_hold (lf_fin f)), (f_bits (lf_fin f)), (@None Z), (f_ob (lf_fin f)), (f_in (lf_fin f)), (f_out (lf_fin f)), ai, ao, (@None Z).
    split; [left; reflexivity|]. cbn [w_s w_r w_c]. split; [reflexivity|]. split; [reflexivity|]. destruct c; reflexivity.
Qed.
