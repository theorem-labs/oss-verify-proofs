(* Written by the OSS-Fuzz proof collaborators. *)
(** * MallocDefs — shared pure definitions for the musl mallocng summaries
      (enframe / malloc side and free side).  No proofs about code here,
      only the arithmetic model.

    Layout reminders (reference binary): size_classes = u16[48] at rodata
    0x103b0; struct meta: +16 mem (group address M), +24 avail_mask (u32),
    +28 freed_mask (u32), +32 packed word W = last_idx[0..4] | freeable[5] |
    sizeclass[6..11] | maplen[12..63]; group: *(u64* )M = meta, slots start at
    M+16 ("storage"), slot [idx] at M + 16 + stride*idx, its [end] =
    start + stride - 4; user pointer p = start + 16*off; in-band header:
    p[-2..-1] = (p - M - 16)/16 (u16 "offset"), p[-3] = idx + 32*min(reserved,5),
    p[-4] = 0. UNIT = 16, IB = 4. *)
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MallocDefs () := KReplay.lz_vm "##DQI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!s`@2!sD=8positive!sKI1!sKG3K!ut72ex01!v629Datatypes3nat00C!s_2Peano!uT0!s]72!sEA1!wS82eq!wR>6to_natK!x5<1C4!sa&9micromega;ZifyClasses;rew_iff_rev!t4<3max!snB5mkrel!tv=of_nat!sF34Znat5Nat2Z6inj_lt!t5Eapp!sK68ZifyInst@!t8%_!v7%_eq!xS:q!zf>8max_spec!wX9or00!x9<4list02I!tq5:ZM!uI,!t?$Proof00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB!|E=!sF%!u`76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!{$F3Op2!z%?!vc$!t8F!si=6option!tZK5!x^<8B!up&!sH6!|S-CZ!sT$Checker_sou!y;?bool!#3g>!sF$1!t@A=!t@0!sR6!|'&4f!zn5!#;M+!#;-,5Lists7ListDef3nthC89OSSVerify6!~~$s4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only:M!s9$Defs<size_c!#8D$C!to78eq_ind_r!#9%A7!#;$%!xZI3!#;K<add!#:^=8inj_succ!sJ>9is_nonneg!z|E3!v~~efs:!v~,".
Open Scope Z_scope.

Definition UNIT : Z := 16.
Definition IB : Z := 4.

(** musl's [size_classes] table (units of 16 bytes), 48 entries. *)
Definition size_classes : list Z :=
  [1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 12; 15; 18; 20; 25; 31; 36; 42; 50; 63; 72; 84; 102; 127;
   146; 170; 204; 255; 292; 340; 409; 511; 584; 682; 818; 1023; 1169; 1364; 1637; 2047;
   2340; 2730; 3276; 4095; 4680; 5460; 6552; 8191].

Definition size_class (sc : Z) : Z := nth (Z.to_nat sc) size_classes 0.

(** Fields of the packed meta word W (meta+32). *)
Definition w_lastidx (W : Z) : Z := W mod 32.
Definition w_freeable (W : Z) : Z := (W / 32) mod 2.
Definition w_sizeclass (W : Z) : Z := (W / 64) mod 64.
Definition w_maplen (W : Z) : Z := W / 4096.

(** [get_stride]: a single-slot mmapped group spans its whole map. *)
Definition slot_stride (maplen lastidx sc : Z) : Z :=
  if (negb (maplen =? 0)) && (lastidx =? 0) then maplen * 4096 - UNIT else UNIT * size_class sc.

(** Slot geometry for group memory [M]. *)
Definition slot_start (M stride idx : Z) : Z := M + UNIT + stride * idx.
Definition slot_end (M stride idx : Z) : Z := slot_start M stride idx + stride - IB.

Lemma size_class_pos : forall sc, 0 <= sc < 48 -> 1 <= size_class sc <= 8191.
Proof.
  ltac2:(KReplay.run1z (kr_t_MallocDefs ()) [] "#'=Up%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000NS11g000iS12g001ES13f0O2S14g001cS15f0g002?S16g002]S17Q!s%'g003BS18g003gS19O1O1S1:O1S1;O1S1<!s7%=O2O2g004Lg004fS1>Q1>Q!tG$5ES1?!t0$5]S1@Q!s%~!s%Tg006<S1A!u;%BO1S1CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1pO2S1qg006[S1rQ1>g0075S1sf2O1f0O3O2i201kpB0120S1tQ1sf1O1g007UQ1?!s5&Q!so%uQ!sj$!s;+!s,$O3g0080Q1uQ15g008[S1vQ13f1O2S1wQ1=!yC$98S1x!sc$0Q1?g009]S1y!sY%:=S1z!s|+wg00:_S1{!sQ$!sW%0Q1sQ10f0i211x!t|$1Q1y!s?$!t;$0O2!s<%g00;Df1f1g00<1S1|Q10f1O2O<Q1pQ1=Q!s8$!td$S1}O<g00<K!t}&g00<mS1~Q11Q15!s;&!uj$0Q1wf1O3O2!sB$2f1Q13!sB-Q13O3O2O2!t]&!s0$0p-!s%&!u:%g00=Gg00=gS20g00>Sg00??S21!sC%?hS22!sQ$BO2Q!s<$Q!s7&@Q!zv$2!s6'AO2O3!w@$@Q!u-$A=S23Q20!wV&A]S24!s5$g00B=S25!t1%B[S26Q10f2O2!vA$C9S27Q10O1O4g00CWS28!s5$g00D5S29g00DYS2:!s;'EDS2;g00EcS2<Q2<g00FCS2=g00FcQ!sN&Q2;Q!sD$Q!s?$GGS2>!sB;kS2?!sB7f4O6g00HOS2@!sb:I3S2A!uO%I^S2B!v9$9O2S2Cg00JAS2DQ!s<&7Q19O1O2S2E!u_$JhS2FO7O7Q!th9Q!tc:5O6Q!t^9Q!tY$Q2CQ2Dg00KHS2G!tI$3O2S2HO4Q!t?%O7g00KkS2IQ2<O1Q29!st9!teP6!teDEg00LMS2JQ!te&=O2S2K!te+Q!t^+!uTCJQ!s],8O8g00M4!sY,!s}$Lg00MVf0f2Q1|g00NHS2Mg00NhS2N!|E%!s6$OHf!zI$Q2NO3dg00P4!vQ%!|z$4S2Oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!~j$5i264__x!~x%6i274__p!sB%7i284__p!sB%8i294__p3!s4$9!}n2Q!~p$f!~L&f0!~g+f3!s9'!~^-1f5Q15f2!w$&PO2Q2PpB1000!s++125!s+$6!s+$7!s+$8!s+$9f0Q12Q13f4O2Q12f4!#3o%5!s:&f4f1f2f3O7i2:7__arith!us$:i2;2z0!s2$;i2<2H!s2%<O4Q1|!#7^+O2O4!{j$PSS2Q!s>$tO2Q!s1&>Q11Q1q!#88+3!#8w&!#8r$!#5V$Q16!|_$g00PmS2R!vD$!sR$g00QIS2SQ1!x/$T!u<$Q2T!sX$8!s%F!#?\$2UO1S2VO1S2WO1S2XO1S2YO1S2ZO1S2[O1S2\O1S2]O1S2^!sZ%_O2O2f0!u;65!u;'!s?$?f!#:p$!sF,6O1f1O3!uS1Q!uN+7O1Q!uI+`!uI&`Q!t?,?f3!sx29O1f4O3g00S4Q1>f5!td'!t,2f0!t$,a!t$&a!t$&i2=1n!w=$=!sd$q!sg8!ti-b!sg&b!sg+>2Hk!yo$!tP$?Q1A!#=b$2cg00SRS2dQ2c!yt%!zo&eQ!#=>,Q1y!sC$z!s_$3!#<'&!vg$!#<<$}O<f0O4Q2eQ!#9w%Q!#9p%Q!#9O%Q!#9H%!#5%;!#3w?!#4[$6!#7e'fg00T9S2gQ2f!#44%!shBfQ2g!sn&2_O2S2h!s^&S2iO7Q2LQ2O!#3e$!#3Y$!#3P$!w12!tP+!wF0!su$jO2f0!}8'?3Hk!s3%?!yc9A!wt,k!wt&k!wt&e!xY$!}:%?Q1@f0!#BX&2lQ1>Q2l!sy9@f1!z^/m!s}&m!s}&!xm&1!s{%Q1A!s|+nQ2dQ2n!xP$!u^'!xr$o!xr:!sd'!sS'|!wc0!y%4o!y%y!x?-16!#=q'1S2!uK$q!y+Iq!sk$h!#;F,!xvH2p!v|&p!~\+!xi%!xb?!vU&!wh+r!sj&r!xg:!xj&O1S2s!wq&t!xo$t!t-<!xr$O1S2u!t5,v!t5&v!xw7B!t#&w!xr$wQ15Q2p!xm&x!xm:B!sI$!xc$!u~%!x^2x!x^~!x^,!#8r+yO2S2z!x^Iz!x^Zy!vc&y!x^NB!wJ,{!se&{!xY;2sO1S2|!wT&}!xU$}!xU;2uO1S2~!t,+30!t,%30!xQ7C!s{%31Q2dQ31!xQ$y!xQ%32!xQ:C!sI$!xQ%y!xQ532!~1~!~10!~4+33O1S34O2S35!xYH35!xYY3!#BP$Q34!xYNC!wR,6!se&6!xY<|O1S37!w\&8Q1>Q38!xY<~O1S39!t,,:!t,&:!xY7D!s{&;!xY$;Q15Q34!xY&<!xY:D!sI$!xY$!uq%!xY2<!~+~!~+0!xY,=O1S3>O2S3?!xYI?!xYZ>!vk&>!xYND!wR,@!se&@!xY;37O1S3!#BJ%3B!xY$B!xY;39O1S3!y`-D!t,&D!xY7E!s{&E!xY$E!xY$>!xY&F!xY:E!sI$!xY%>!xY6F!xY~!xY,:O1S3GO2S3H!xLIH!xLZG!v^&G!xLNE!wE,I!se&I!xL<AO1S3J!wO&K!xL$K!xL<CO1S3L!t,,M!t,&M!xL7F!s{&N!xL$N!xL$G!xL&O!xL:F!sI$!xL%G!xL6O!xL~!xL+2UO1S3PO2S3Q!xLIQ!xLZP!v^&P!xLNF!wE,R!se&R!xL<JO1S3S!wO&T!xL$T!xL<LO1S3U!t,,V!t,&V!xL7G!s{&W!xL$W!xL$P!xL&X!xL:G!sI$!xL%P!xL6X!#=$~!#=$,!#<v$YO1S3ZO2S3[!xTI[!xTZZ!vf&Z!xTNG!wM,\!se&\!xT<SO1S3]!wW&^!xT$^!xT<!{C$_!t,,!#UZ%3`!xT7H!s{&a!xT$a!xT$Z!xT&b!xT:H!sI$!xT%Z!xT6b!#<{~!#<{,!xT%cO1S3dO2S3e!xTIe!xTZd!vf&d!xTNH!wM,f!se&f!xT<]O1S3g!wW&h!xT$h!xT<_O1S3i!t,,j!t,&j!xT7I!s{&k!xT$k!xT$d!xT&l!xT:I!sI$!xT%d!xT6l!~&~!~&0=O1S3mO1S3nO2S3o!xTIo!xTZn!vf&n!xTNI!wM,!#Sy%3p!xT<gO1S3q!wW&r!xT$r!xT<iO1S3s!t,,t!t,&t!xT7!#={&u!xT$u!xT$n!xT&v!xT:J!sI$!xT%n!xT6v!xT~!xT,;O1S3wO2S3x!xLIx!xLZw!v^&w!xLNJ!wE,!#Sg%3y!xL<qO1S3z!wO&{!xL${!xL<sO1S3|!t,,}!t,&}!xL7K!s{&~!xL$~Q!#^G%8!|/%40O1S4!#^R%4!#S8:KQ4!#^H&4!#^C54!#S8~!#S8'2VO1S43O2S44!x\H44!x\Y43!vn%43!x\NK!wU+45!se&5!x\<zO1S46!w_%47Q1>Q47!x\<|O1S48!t,,9!t,&9!x\7L!s{&:Q2dQ4:!~&$!$$-$S4;!xL:L!sI$!~&%w!xL6;!#7X~!#7X-cO1S4<O1S4!t~$>!xTI>!xTZ=!vf&=!xTN!#LQ+4?!se&?!xT;46O1S4@!wW&A!xT$A!xT;48O1S4!#_;+4C!t,&C!xT7M!s{&D!xT$D!~2,1:O1S4EO1S4F!xd&G!xd:MQ4F!~2'F!xd6G!xd~!xd0mO1S4HO1S4IO2S4J!xdIJ!xdZ!#RW%4I!xdNM!w],K!se&K!xd<@O1S4!}='M!xd$M!xd<BO1S4N!t,,O!t,&O!xd7N!s{&P!xd$P!xd'7!#QN$4QO1S4R!xd&S!xd:NQ4R!xd'R!xd6S!#^O~!#^O-;O1S4TO1S4UO2S4V!xdIV!xdZU!vv&U!xdN!w]-W!se&W!xd<LO1S4X!wg&Y!xd$Y!xd<NO1S4Z!t,,[!t,&[!xd7O!s{&\!xd$\Q15Q4!#zf%4]!xT:O!sI$!xT%!#zf54]!#=F~!#=F'WO1S4^O2S4_!xLI_!xLZ^!v^&^!xLNO!wE,!#RG%4`!xL<XO1S4a!wO&b!xL$b!xL<ZO1S4c!t,,!#Of%4d!xL7P!s{&e!xL$e!~2,3YO1S4fO1S4g!x\&h!x\:PQ4g!x\'g!x\6h!#7p~!#7p,!#=Q$iO1S4jO2S4k!xdIk!xdZ!#Qp%4j!xdNP!w],l!se&l!xd<aO1S4m!wg&n!xd$n!xd<cO1S4o!t,,!#O7%4p!xd7Q!s{&q!xd$q!#Hb,!xd$rO1S4s!xd&t!xd:QQ4s!xd's!xd6t!#tt~!#tt-8!#=Y%uO1S4vO1S4wO2S4!#NPH4!#NPY4!#NP%4!#NPNQ!we,!#NP%4!#NP;4!uJ$!#NP%4{!xl$!#NP;4oO1S4!#NP+4!#NP%4!#NP7R!s{&~!xl$~Q15Q4=!x\%50!x\:R!sI$!x\%=!x\550!~B~!~B0TO1O1S51O2S52!xQH52!xQY5!$3P%51!xQNR!wJ+5!#O+%53!xQ<zO1S54!wT%55Q1>Q55!xQ<|O1S56!t,,7!t,&7!xQ7!#jx%58Q2dQ58!~?-cO1S59O1S5:!xa&!#NU:SQ5:!xa&5:!xa6!#NU~!#NU'2XO1S5<O2S5=!x\I=!x\Z<!vn&<!x\NS!wU,!#{4%5>!x\;54O1S5?!w_&@!x\$@!x\;56O1S5!$9~+5B!t,&B!x\7T!s{&C!x\$C!~/$I!xL&D!xL:T!sI$!~/%I!xL6D!~/~!~/0i!~/%EO2S5F!xQIF!xQZE!vc&E!xQNT!wJ,!#{9%5G!xQ<?O1S5!#nY%5I!xQ$I!xQ<AO1S5!#`3+5!#OA%5K!xQ7U!s{&L!xQ$L!~/&4uO1S5M!xY&N!xY:UQ5M!~#'M!xY6N!xY~!xY0v!xY%OO2S5P!xYIP!xYZ!#R#%5O!xYN!#yX+5Q!se&Q!xY<HO1S5!#<8%5S!xY$S!xY<JO1S5!y`-!#Ou%5U!xY7V!s{&V!xY$V!#Ha+40O1S5WO1S5X!xa&Y!xa:VQ5X!xa'X!xa6Y!#B{~!#B{0!#=H&ZO1S5[O2S5\!xiI\!xiZ!#R+%5[!xiNV!wb,]!se&]!xi<RO1S5^!wl&_!xi$_!xi<TO1S5`!t,,!$PN%5a!xi7W!s{&b!xi$b!#=M+!xi%cO1S5!#uV%5!$Oj:WQ5!#uV&5!#uV55e!#=M~!#=M'YO1S5fO2S5g!x\Ig!x\Z!#z=%5f!x\NW!wU,h!se&h!x\<^O1S5i!w_&j!x\$j!x\<`O1S5k!t,,!#OK%5l!x\7!#ZM%5m!x\$m!x\'<O1S5!#uV%5!$OL:XQ5!#uV&5!#uV55o!~?~!~?3!#=X%pO1S5qO2S5r!xaIr!xaZq!vs&q!xaNX!wZ,s!se&s!xa<iO1S5t!wd&u!xa$u!xa<kO1S5v!t,,!#P#%5w!xa7Y!s{&x!xa$xQ15Q4U!xY&y!xY:Y!sI$!#C0$U!xY6y!xY~!xY3!#=X%zO1S5{O2S5|!xYI|!xYZ!$NY%5{!xYNY!wR,!#Re%5}!xY<tO1S5~!w\%60Q1>Q60!xY<vO1S6!$Uz+62!t,%62!xY7Z!s{&3Q2dQ63!#=],E!vc$6!$Ir%65!xf:ZQ6!$Ir&6!$Ir565!xf~!xf/5ZO1S66O1S67O2S68!xaH68!xaY6!#R6%67!xaN!#iB+6!#z<%69!xa<~O1S6:!wd&;!xa$;!xa;6!wp$<!t,,!#w[%6=!xa7[!s{&>!xa$>!#=U,!xa&?!xa&@!xa:[Q6?!xa'?!xa6@!#=R~!#=R'!x^$AO2S6B!xYIB!xYZA!vk&A!xYN[!wR,!#zA%6C!xY;6:O1S6!$S~%6E!xY$E!xY<<O1S6!$E[+6!#OU%6G!xY7\!s{&H!xY$H!~<-Q!xY%!#T-%6J!xY:\Q6!#T-&6!#T-56J!~<~!~<0pO1S6KO1S6LO2S6M!xaIM!xaZL!vs&L!xaN\!wZ,N!se&N!xa<DO1S6!#tb%6P!xa$P!xa<FO1S6!#el+6!$K>%6R!xa7!$E^%6S!xa$S!~<-!xa&T!xa&U!xa:]Q6T!xa'T!xa6U!xa~!xa0z!t~%VO2S6W!x^IW!x^Z!$N%%6V!x^N]!wW,X!se&X!x^<OO1S6!#B5%6Z!x^$Z!x^<QO1S6!#3H,!$KH%6\!x^7!#OH%6]!x^$]!~A,2V!v^%^!x^&_!x^:^Q6^!x^'^!x^6_!$$z~!$$z,!#=R$`O1S6aO2S6b!xaIb!xaZ!#R@%6a!xaN^!wZ,c!se&c!xa<YO1S6d!wd&e!xa$e!xa<[O1S6f!t,,g!t,&g!xa7_!s{&h!xa$hQ15Q4!xT'i!xT:_!sI$!#Hm$!xT7i!#=J~!#=J'!u]$jO2S6!#{<H6!#{<Y6!#{<%6!#{<N!$TC+6!#Ro%6!#{<;6dO1S6!#{<%6n!xL$!#{<;6fO1S6!#{<+6!#{<%6!#{<7`!s{&q!xL$q!#=J,f!~/%r!xY&s!xY:`Q6r!~/'r!xY6s!#7g~!#7g,!#=E$tO1S6uO2S6v!xaIv!xaZu!vs&u!xaN!#^0+6!#Ro%6w!xa<mO1S6x!wd&y!xa$y!xa<oO1S6z!t,,!#P1%6{!xa7!$/Z%6|!xa$|!#=J,!xa&}!xa&~!xa:aQ6}!xa'}!xa6~!#T'~!#T'0!#=M%70O1S71O2S7!#{FH7!#{FY7!#{F%7!#{FNa!w_+7!#{F%7!#{F;6xO1S7!#{F%75Q1>Q7!#{F;6zO1S7!#{F+7!#P6%7!#{F7b!s{&8Q2dQ78!~I-r!vc%9!xf%7:!xf:bQ79!xf&79!xf57:!~I~!~I0`O1S7;O1S7<O2S7!#{KH7!#{KY7!#{K%7!#{KNb!wZ,!#{K%7!#{K;74O1S7!#{K%7@!xa$!#{K;76O1S7!#{K+7!#{K%7!#{K7c!s{&C!xa$C!~I-!xa&D!xa&E!xa:cQ7D!xa'D!xa6E!#=_~!#=_'\O1S7FO2S7G!xYIG!xYZF!vk&F!xYN!$>T+7H!se&H!xY<?O1S7!$eX%7J!xY$J!xY<AO1S7!$W&+7!#P6%7L!xY7!#D&%7M!xY$MQ15Q4j!xL&!#{K:d!sI$!#C,$j!xL6N!#H[~!#H[-t!zL%OO2S7!#{KH7!#{KY7!#{K%7!#{KNd!wJ,!#{K%7!#{K;7IO1S7!#{K%7S!xQ$!#{K;7KO1S7!#{K+7!#{K%7!#{K7e!s{&V!xQ$V!~+-!%c#$7W!x^&!$w9:eQ7W!~+'W!x^6!$w9~!$w9-7!%={$7YO2S7Z!x^IZ!x^ZY!vp&Y!x^Ne!wW,!#|#%7[!x^<RO1S7!#^9%7]!x^$]!x^<TO1S7!#O?+7_!t,&_!x^7f!s{&`!x^$`!#=G+5!%3=$7a!x^&!$wC:fQ7a!x^'a!x^6!$wC~!$wC-7;!t~%cO2S7d!x^Id!x^Z!#S1%7c!x^N!#Ri+7e!se&e!x^<\O1S7!wa'g!x^$g!x^<^O1S7h!t,,i!t,&i!x^7!$x=%7j!x^$j!~>,!x^'k!x^&!$wM:gQ7k!x^'k!x^6!$wM~!$wM'2]O1S7mO2S7n!xYIn!xYZ!%OW%7m!xYNg!wR,o!se&o!xY<fO1S7p!w\&q!xY$q!xY<hO1S7r!t,,!#|A%7s!xY7h!s{&t!xY$t!#HZ,H!xY%u!xY&!$wR:hQ7u!xY'u!xY6v!#NB~!#NB-7Q18Q6KO!%NE$7wO1S7xO2S7y!xkIy!xkZx!v}&x!xkN!}?-z!se&z!xk<pO1S7{!wn&|!xk$|!xk<rO1S7}!t,,~!t,&~!xk7!$/_%80Q2dQ80!#=^,!xk%8!$wa%8!$wa:iQ8!$wa&8!$wa58!%Ks~!%Ks/8!#=a&83O1S84O2S8!%KsH8!%KsY8!%Ks%8!%KsN!%/A+8!%Ks%8!%Ks;7{O1S8!%Ks%88Q1>Q8!%Ks;7}O1S8!%Ks+8!%Ks%8!%Ks7j!s{&;!xf$;Q15Q4!$wn%8!%Ks:j!sI$!#Hq$!$wn58<!~F~!~F6`!~F&8=O1S8>O2S8!%KxH8!%KxY8!#SE%8!%KxNj!wW,!%Kx%8!%Kx;87O1S8!%Kx%8B!x^$!%Kx;89O1S8!%Kx+8!%Kx%8!%Kx7k!s{&E!x^$E!~F-u!vc%!$wu%8!$wu:kQ8!$wu&8!$wu58!$wu~!$wu'2^O1S8HO2S8I!xYII!xYZ!#SE%8H!xYN!$>V+8J!se&J!xY<AO1S8!%/b%8L!xY$L!xY<CO1S8!$xt+8!#|U%8N!xY7l!s{&O!xY$O!#Hy,W!xY%!%Fl%8Q!xY:lQ8!%Fl&8!%Fl58Q!#NY~!#NY-w!t~%RO2S8S!x^IS!x^Z!$#@%8R!x^Nl!wW,!%va%8T!x^<KO1S8!$U<%8V!x^$V!x^<MO1S8!$FD+8!#|U%8X!x^7!#qB%8Y!x^$Y!#Hy,!x^&!%Fv%8[!x^:mQ8!%Fv&8!%Fv58[!x^~!x^/83!t~%\O2S8]!x^I]!x^Z!$#@%8\!x^Nm!wW,!$x`%8^!x^<UO1S8!#zN%8`!x^$`!x^<WO1S8!#ka+8!%y:%8b!x^7n!s{&c!x^$c!~>-c!v^%!$PP%8!$PP:nQ8!$PP&8!$PP58e!x^~!x^0=!t~%fO2S8!$PUH8!$PUY8!$PU%8!$PUNn!wW,!$PU%8!$PU;8_O1S8!#Gt&j!x^$!$PU;8aO1S8!#8},!#|d%8!$PU7o!s{&m!x^$m!~>-!x^&!$PZ%8!$PZ:oQ8!$PZ&8!$PZ58!$PZ\i!xaBh!wtN2jQ12Q2_!wgN!$#?+8!$#?%8!%Kf;8i!%|a%Q2d!s9'kO1S8!%Ky$!&@S$T`S8rQ!s%~!s%U1y!&B0$!up%O2!s0~!s0~!s0~!s0~!s0~!s04!}x$!$-W98q!}r$rf0!sX,!{F$1S8tQ!s%~!s%U!zm%O1S8uO1S8vO1S8wO1S8xO1S8yO1S8zO1S8{O1S8|O1S8}O1S8~O1S90O1S91O1S92O1S93O1S94O1S95O1S96O1S97O1S98O1S99O1S9:O1S9;O1S9<O1S9=O1S9>O1S9?O1S9@O1S9AO1S9BO1S9CO1S9DO1S9EO1S9FO1S9GO1S9HO1S9IO1S9JO1S9KO1S9LO1S9MO1S9NO1S9OO1S9PO1S9QO1S9RO1S9SO1S9TO1Q1{!wz$!w}%0Q1@!x$$yQ8tg00U=S9UQ8kQ9T!sO>Q9UQ8aQ9S!sJCWQ9R!sJCMQ9Q!sJCCQ9P!sJC9Q9O!sJB7}Q9N!sJCrQ9M!sJChQ9L!sJC^Q9K!sJCTQ9J!sJCKQ9I!sJCAQ9H!sJC6Q9G!sJB6zQ9F!sJCoQ9E!sJCfQ9D!sJC[Q9C!sJCQQ9B!sJCFQ9A!sJC<Q9@!sJC1Q9?!sJB5vQ9>!sJCkQ9=!sJC`Q9<!sJCTQ9;!sJCJQ9:!sJCAQ99!sJC6Q98!sJB4|Q97!sJCoQ96!sJCcQ95!sJCZQ94!sJCNQ93!sJCBQ92!sJC8Q91!sJB3|Q90!sJCsQ8~!sJCiQ8}!sJC_Q8|!sJCUQ8{!sJCLQ8z!sJCCQ8y!sJC9Q8x!sJB2~Q8w!sJCuQ8v!sJB!&E-%8u!sNAf1!#E>'|!sD$!#=\$2O<!s$~<!&`]+!#KQ'sg00Uaf2O!#Ie$3Q1yf2O1O2!&Tw%!#Ko35!s<$!#Ku$f1Q!&^W$1O2O4!#L'+9!#QcU!&-u$!&\f$!&@;%2S9!%U\+!&[?A!t&>g00VFS9WQ10Q!s+~!s+~!s+~!s+,VQ2fO3!s'~!s'~!s'Z!&_{,!yw,!&ab83O6O8O8!#SV:pB0125!s+$7!&^A&4Q15Q!#Q7U!s%~rf!#R7~!#R7~!#R7~!#R7~!#R7~!#R7<f3!&dj97f!$|{;!s%~!s%Tf4!#ya$!s$}!#]_'9!#lY%9!#lY&Q1yf4O1f1f2O4!#^Q$i2@4cstr!s4$@!#^_$!#^,$!s+$0f0O1n0112=0102011112=f0O1!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK~!sK&!'4#%:O1f0O6i2A1H!sU$A!sa%f1f0O2n21010!s#$12!s/&!sL-0!sL'01!sL,!sO%i2B1EpB212!$6;1g00ViS9Y!#R{$Q12Q!s2%!#sz&i2C3Hsc!t-$Ci2D2!s2&Do").
Qed.

(* ------------------------------------------------------------------------- *)
(* enframe: slot-offset cycling and the in-band sizes                  *)
(* ------------------------------------------------------------------------- *)

(** [slack] = number of spare 16-byte units in the slot for a request of [n]
    bytes: [(stride - IB - n) / UNIT]. *)
Definition slack_of (stride n : Z) : Z := (stride - IB - n) / UNIT.

(** musl's "m |= m>>1; m |= m>>2; m |= m>>4" on [slack]. *)
Definition smear (slack : Z) : Z :=
  let m1 := Z.lor slack (slack / 2) in
  let m2 := Z.lor m1 (m1 / 4) in
  Z.lor m2 (m2 / 16).

(** The offset (in UNITs) finally used by [enframe], from the candidate
    [off0] = ([p[-3]] <> 0 ? u16 [p[-2]] + 1 : ctr) mod 256.
    Always [0 <= enframe_off slack off0 <= slack] (RefEnframeArith). *)
Definition enframe_off (slack off0 : Z) : Z :=
  if off0 <=? slack then off0
  else let om := Z.land off0 (smear slack) in
       if slack <? om then om - slack - 1 else om.

(** [reserved] = end - p - n for the user pointer p = start + UNIT*off;
    the 3-bit code kept in p[-3] is [min reserved 5]. *)
Definition reserved_of (stride n off : Z) : Z := stride - IB - n - UNIT * off.
Definition res_code (reserved : Z) : Z := if reserved <? 5 then reserved else 5.

(** In-band u16 "offset" field of the user pointer: (p - M - 16)/16. *)
Definition inband_off (stride idx off : Z) : Z := (stride * idx) / UNIT + off.
