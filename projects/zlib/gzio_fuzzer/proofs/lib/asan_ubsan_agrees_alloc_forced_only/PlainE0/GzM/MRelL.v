(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MRelO.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MRelL () := KReplay.lz_vm "##JVI47Corelib4Init9Datatypes6option00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00C:!t'm7PlainE03GzM4MRel3RGo!uV,7Numbers7BinNums1Z00!ut25Logic2eq!s@4!v6,4bool00C!v4q5GzLib6not_rw!t&uOps4gretK!v+?3!sD=8positive03!tkx5gbind!w:<3sum!w9wOps7c_lseekC!{Lz_fd!w;@1!tGy8SEEK_CURC56Stdlib6ZArith6BinInt1Z3eqb!tJy6g_mode!t'y7GZ_READ!uN=su!uNz5s_ain!vR|strmK!#74B1C!#4`66eq_indK!#4|:1K!#4|@1!#7,~l6rh_!#4&/!tR82!uP89False_ind!sE88!uo%_rC!t'<negb!sD<3or!yCz8GZ_WRITE!vy~el7rc!|z%!t3~l4rg_c!wE<transC5!#59'!#51%6IntDef!#3n%!zs;sym!#<q75!xe$!#=694True00K!sB=!{6~!w;$h_bind!t3{5MRelO2Rc!t/~elO9R_!#;B%!w+83and00!#6e;2le!~/<3sum!#4X95proj1!s|<6eqb_eq!sa83not!s_<7eqb_neq!tbA2!#5>~l6rc_ain!t2~el5rc!#?8/!u\2!#8u&2!#Euw:gzoffset64".
Local Open Scope Z_scope.

Ltac nrm_L E := unfold not_rw in E.

Section Lib.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).
Local Notation RGo := (RGo RD RI).







Lemma R_gzoffset64 : forall (f1 : option G1) (f2 : option G2), RGo f1 f2 ->
  RM eq (gzoffset64 ops1 f1) (gzoffset64 ops2 f2).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MRelL ()) [] "#$DQp%1p%2p'2g0000S10g000RS11p,2p1p,3DS1p,3IS1O3S12O1Q10Q!sD%2!sD$2!sD$2O3S13O1g001oS14!sd&!sK'1!sQ-!su%2p,2RDp,2RIf1f0O:!s~$2Q!saR0f2O:p,2RMg003PS15Q15g003nS16Q15!t~&2p,2M1!s6$f1g004HS17!s:,g004hS18!uj4f0O4g006DS19!sU$!sH4p,4ops1!tD%7^S1:g008<S1;O1O7S1<g008aS1=!se@g00:<S1>Q!u6$O2S1?!sx%:[S1@!saC<8S1A!u2;=SS1Bg00>1S1CO8Q1?Q!t6'!v3-0Q!uWEQ17!tc%?PS1Dg00?mS1E!tF52!tF$AJS1FO2g00BhS1Gf0g00CES1H!sR/g00DaS1I!sk8O3O2f0n010!s#$20000O7Q1<i201ri211oi221zn20011!sE$21012110122pB0120O9!sf01!sd$31fi241gn101123!s^$112400!yC$3p,2M2!v6%3Q!y>%!s5%Q!y9%!{_0f0O4!v[&2!sC4!v[%2!v[$:Q!y&'JQ!x}%!sV>?!sY$@!sLBA!t\:BQ!xY72!xY1!t|A7!s+$DQ!xO%!t212O4Q1FO2Q1Gf0Q!x@&!sC&Q!x;%!sW4!x;;J!x+OS1KQ1J!w}5O5i251HpB1125f2!#3NTg00F>S1LQ12f0O2f3!#4>%3!snRQ!si%2O2f0!#4F%!wF%Q!#4<'!#3},Q!#3x63O4Q1<Q!#37A!y80!sL>A!t/:!y89!~kT!y8,!t215!y87!sC&Q!~M75!~M>!~>Q!}w21Q!yJ:S1MO5!yH&4!xX\3O2!s0$3f0O2S1NO:g00F`S1O!v<$!v964O4S1P!w7%!y4U5O4S1Q!y7~!t2'R!y:~!y:%7!y:&S1S!y=L7!y=jS1T!#8#D2O4S1UQ!#7U~!#6I$!#7Ulf2!#7?P4!vn%S1V!#7BcO5!s>$2Q!{a&A!{a8!{^;!wU3!w=mf0!w#nSQ!vHv!{]E!wm$S1W!v\~!v\:Q!~g=!v]YGf0!#;e$!vcl8!z#:7g00G<S1XQ17!#7D$Y!vP$7Q1Qf0O3!s0$!s6%8!#3p7f0O3!#7KBf1!#72~1f8O4S1Z!#72~!t5$:O4S1[!#75%\!#75K:!#758S1]!#=OU!#75B5O4S1^!{@nZ!{@h]!zyVi262HbpB1126f1!zD>6O4S1_g00GVS1`O3!v784O4S1a!si$!{H+^f0O3S1b!{K3!s`1!{K&S1c!{N8<!w[0f1!#;Qr!ub1;O4S1d!#L'u!t51=!#EqR=!{K;e!#L-UfO5i273Hb0!xl$7!xl2!we1!xl$gQ1`O3S1hg00H6S1i!~H'!uz%!#F-B!~^$!v:&!#F<+!x]$p,2RH!xb3!#Q\$!s-,X!sD$!#Qr%2!sN%!sL3O3eODS1j!uk$!z-+gg00IZS1kO3S1lg00J:S1m!z#;!ym|:O4S1n!ym'S1o!yp|<!ypS<!yp;p!ypDS1qO9O5g00JYS1r!td$E!~?8S1s!w2'7g00K7S1tg00KUS1uQ1Df0!u&&Df0g00L2S1vO2O2O1S1wQ1kO3!#<V$f0Q1[g00MQS1x!z7Ef:f7g00O6S1y!zeG!#`_':f7f6O;O9S1zO6!yb'tQ1uQ1\!w@$[Q!tp,{!tp$g00PXS1|!sQ$k!sT%g00Q6S1}!wp8;O4S1~!uo&}Q1~!sy,20Q1`g00QUS21Q17Q20Q1kf0O4f4!t^,k!}K$Q1O!s4'7Q17p-0!vb$R1S22g00RNS23i281bn01128!xN'i291e!vt$9g00RjS24Q1`f0O6Q22Q1mQ22f0O2S25i2:2H0pB212:i2;3Heq!s3$;!s+$7O!x{%7!t,&1!#3k$f0O1!sF%!s+$8!sJ$!u0+_!vP$Q!#8~+!#8q$!#8O8!#@ehd!#@Mge!#?9EQ1f!#U&%7f1Q1hQ!#3v9!uNi!#3[+26!uQ`p!uQDS27O9Q1JO5Q!~K&!~3,Q1w!zL$!}^-Q!|J/{!zj&!|,%`!{7%Q!{C,`!{C3`!y9&O!s4'!{C+Q23Q22!{41!{/%Q24!|5%!{&$25!zr%!zk7Q1lg00SF!#:er?!w}'5g00TkS28!x^+26Q1oQ27Q1qg00VL!tIsn!xz'BQ1C!s%$!#;|$nO2!s1'B!s1,CO2OG!t~&28f1f0O2g00X4!t~$?f2f1O3!yc,-0f!sE$OS29Q1B!~x%:Q23i2<2r1i2=1k!yQ&<!yQ'=!yQ%!{a7!zb53!#J\c?!#;?R?!#;?92;!{p>!#=K62!#=KF!s|%!#<=9O5f0!w?&4f3!w?25Q!w0$!v}9!|/$?f6Q1?!w0J7!w0dC!w0SC!w0;<!w0R!#AUG!s|%!w0<!~_$8!vP$!{s$?f0!#E%%?f7!#TA$>!vd-?f9!s;0p-0f1!wX?!wMJ2!wMdG!#cA&2=!wPLGO4O3S2>!wS7?!{]x?!wS@i2>2H1pB112>i2?4Heqs!s4$?f1!wH,:g00Xk!tO%f0O3O3Q!#45$1O2Q!#KR~O1!wI&!w%%2Q!vX$2!vX3@Q2@!sI$!#R[-!w{9H!w{&!#[B1!sS9JO4S2A!xS&B!sY%6!y-+f1Q1Gf6!xeGK!#e8%2Cf6!u33DQ2DO3i2@4Heq!#Ue$@!#Ow+!tg9I!z9+EQ1`O3g00YJS2F!s\&2B!#>+%!t{%E!t_8S2GQ1FO3S2HpB100!#5W$5Q!ug%3S2I!tR,!sQ%2S2J!#?K%1000g00Ye!sU&!#yi$2I!#:}%2C!#P4'2CQ2CO3e!#>J&012@!tu'E!#?J$!u-0!#I@$ZES2KQ2HO1!tj&2KQ2IO1S2L!sR'J!#K^%!tY&Z^!tY1L!tY%f6!tX'f6f6!tV2!#@R,1!#GY,@!#GY$OD!sL$>!s+$?!#B7&O!{~2[?!{~13Q!#Ra%!s^4i2A1s!}?&A01!#t2$!}D$2!#d=$!tE$?!s+$Af5f1O6!so-:!#>b$!sf$0000!}|$!y_%!sF%!#6V$i2B1a!s1$BOJ!#BJ$!#J7,1!#J7:!sJ:6!sJ%!#m[F1O4!x$$[^!~cEf4f1Q!#OyQ4!uv$;S2MO9O6!#pU71O4S2Ng00]B!tRJ!ss'E!ss8Q!#RBG!sn,!vi$5i2C2g!#Fe$C!yE%!#yIV1O2g00^eS2OQ13O1S2PO:!#L8:!#x~B2!$#4~!t/+!#hlnP!#@o-W!#~QgJO5f0!#KF%5!#~H$1!}<'4!{Z'!x/%D2g!s2%D!x/W2OQ12O1S2Qf1!$+pZ2Q!$+i;<Q!$$B,2!t&XQ1N!yc=<!#kKD!|&$!#g+j2N!$3q~!t~$3O!$3qQ3!$3qi!z1/!~p]2QQ!~\%j!z{E!sB:!xW5g00_GS2R!}K@f2O6Q!sJ%!wD<f1O6O5e!|J'E2f!ug%Ei2F2f!te%Fo").
Qed.



End Lib.
