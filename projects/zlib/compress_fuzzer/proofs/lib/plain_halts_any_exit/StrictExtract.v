(** * StrictExtract — piece 1 of the header-segment selection walk
    (an earlier development run lane fork, dynsel parcel).

    (i)   [strict_extract]: the strict header decoder's success unpacks
          into the read chain + every guard boolean (pure destruct chain
          on Gap7Strict.decode_dynamic_tables_strict, :183-220).
    (ii)  [code_for_256_lens]: the missing-EOB connective — a code FOR
          symbol 256 forces a nonzero length at index 256.
    (iii) [accepts_transport]: build_accepts_b (t0 = tnone, zlens view)
          transports o_ret = 0 to the machine's it_model call at any
          window-agreeing lens array and any accumulator table, via
          ItGModelExt.it_model_lens_ext + Gap7Strict.it_model_tbl_ext.

    PA-EXPORTS: strict_extract, code_for_256_lens, accepts_transport,
    nth_error_firstn_some.
    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff Inftrees DeflateSpec ItGModelExt.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import Gap7Strict.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_StrictExtract () := KReplay.lz_vm "##@6I47Corelib4Init9Datatypes4list00!sF=bool!sF>3na!se55Logic2eq!s_>6option!tI?prod00C89OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit:Gap7StrictLdecode_dynamic_tables_s!sC$K!tyC1K!tyA1C:!tyb4Spec8PngModel4Bits9read_bitsK!wJ@2!sEA1!w,,7Numbers7BinNums1Z00K!x/;!uJs;DeflateSpec?!uQ$cl_lengthsC!tS13Nat3addC56Stdlib6ZArith6BinInt1Z6to_natC!w\<andb!wZsHuff?valid!u,'_b!zao?build_accepts_!u6s8Inftrees8CT_CODESK!y/?2!sD=8positive!{~/!sK=3!y_~<!y_$!y\45Lists7ListDef6firstn!sE;5skipn!z&+5!z%$8PeanoNa!zJ%leb!z&<6!tL%!wt{7CT_LENS!w0G2!yI~_DISTS!#6$C2!#8_9x!#8y93and!#433!#9{21!sa3!wc$2le00C4!w}&4Bool!s'$=andb_true_iffC!tD77f_equal!tF=list01C5!w;+!w3&6PosDef3Pos!#43%!sjB2!tO86eq_ind!sB88!sB%_r!#7A9x!#:,3!vi-1!{-?6leb_le!w4B!x195False!x4:4True!#9B9!sB%1!ua89!s{$_ind".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(** (i) The unpacking. *)
Lemma strict_extract : forall bits lit dst r3,
  decode_dynamic_tables_strict bits = Some (lit, dst, r3) ->
  exists hlit r1 hdist r2 hclen r3a cl r4 ls,
    read_bits 5%nat bits = Some (hlit, r1)
    /\ read_bits 5%nat r1 = Some (hdist, r2)
    /\ read_bits 4%nat r2 = Some (hclen, r3a)
    /\ read_cl_lengths (Z.to_nat hclen + 4) r3a = Some (cl, r4)
    /\ valid_lengths_b cl 7%nat = true
    /\ Gap7Strict.build_accepts_b CT_CODES cl 7 = true
    /\ read_lengths cl (Z.to_nat hlit + 257 + (Z.to_nat hdist + 1))%nat r4
       = Some (ls, r3)
    /\ lit = firstn (Z.to_nat hlit + 257) ls
    /\ dst = skipn (Z.to_nat hlit + 257) ls
    /\ valid_lengths_b lit 15%nat = true
    /\ valid_lengths_b dst 15%nat = true
    /\ (length lit <= 286)%nat
    /\ (length dst <= 30)%nat
    /\ Gap7Strict.build_accepts_b CT_LENS lit 9 = true
    /\ Gap7Strict.build_accepts_b CT_DISTS dst 6 = true.
Proof.
  ltac2:(KReplay.run1z (kr_t_StrictExtract ()) [] "#'^pp%1p%2p%3p%4p%5p'2g0000S10g000PS11O1Q!s3$10S12!s3$Q!s-+1O1g001OS13g001iS14g002KS15Q15!sQ02O1O2S16!s^'O2S17O1S18g002kS19f3!st$4TS1:Q17g0056S1;Q!sZ,Q1;!sz3f2f1O4f0O4O2O3g005VS1<g0074S1=Q!s%-g007SS1>O1!s$%S1?O1S1@f4O2S1AQ14Q15g0082S1B!tt/CO1S1Dg008PS1EQ1Df0O2S1FQ13Q1DQ1<Q1@f5O2f0O3!sl$C!s@07O2S1G!sC%3Q18!sI'8f1!vB$!t:+Q18f0!sD+!sd&0O2!sLD?!t_%H!sO;5!wz3O2S1IQ!w@$8jS1Jg00:US1Kg00:lS1Lf!se$?!uI$2S1M!si6!t+&1!sl%;LS1Ng00;jS1Of1!w:'@!w-%PO2g00=NS1Qg00>jS1Rf1g00@KS1Sg00@iS1TQ1Tg00ANS1U!wf'VO3O2S1W!u;$!t~&B3S1Xf1Q1K!s%$Lf:O1Q!xW1!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%+P!#4q&!#4y+Y!s93!sG3Z!sGA!s$~!s$~!s$~!s$~!s$_S1[O2!#5P%7!#5P%>!#7w$\!#9x&!#7R>Q1N!s%1Og00C[S1]Q1!s~'=O1Q1[O2S1^f1O3S1_Q1YO2!sR%D:S1`!sR$!sC&a!sC$O2g00DXS1bg00E8S1c!sJ$_O2!{BR!s%M[!vLE!s$;S1dO2O2Q1bQ!tw&aO2Q1Z!s;%Qg00EXS1eQ1_Q1S!#:7$G8S1fQ1fQ!#:=&O1S1gO3!sW'G]S1hQ1a!sW$fQ1T!sO+S1i!sM%:Q17Q!#@^B!tB$a!#@`&g00I>S1jQ!#Aa$kn010!s#$20100i201pi212lsi222r5n2001120000121!s%$2Q1ki231xn10112300021!sJ%Q!sv542cli252r4!sq34125Q1k!sl5i265hcleni272r3!s^36127!s^:85hdisti292r2!s^38129!s^8S1li2:4hliti2;2r1!s`3:12;S1m!sc8!wKJf7f6O4f5O4O2S1nO3g00I`S1oQ1B!s%$o!sc,!s-'!sB^!xp3!sLGg00J:S1p!#EA$f;!uP$C!uB$!#D0'f8f7!u9%qO3Q!sR'Q1G!sS86!uf'rO3S1s!sV-<Q1?f5!{%&!s]34f3!s]%tO3S1u!s]'4Q1IO1S1vQ1J!#3^%4O!#E'%3O2S1w!st$I!wD31!#II&O2S1xO3S1y!sy'1Q1Of2Q1PO2S1zg00JUS1{O3S1|!sI-QQ1Rf2Q1VO3S1}Q!sG%~!sG'vQ1Xf2!#Dl+8O!#5B%20!s8&6O!#6T-21O2f1O3S22!t~=0f?!#KE$!t4'!y\&AQ!#6U$20f0O3S23!sH4@Q!#6K$!sH'4!sH,!ud$A!#6x%{!s>2@!s>0g00K5S25!#4{$fAO2Q1dO2Q1pQ!s;+@!#57%!vH1efAQ1gO3!sp&!s>+hf@Q1i!s>&O2!s$;S26O2pB0121!s-&5!s-&4O2i2<3r3a!s5$<!s=&!sU'9!s-&8!s-&;!s-&:O2i2=1HpB112=i2>2E1!s2$>f1!z9$!#LO0!#M|,9O2S27!z`%f0O2S28!#N/+!#M,21Q1l!#3=6!~}K9f8O4!|j%O3Q!~u~!~uT!}l-!v$$;O2Q!~\+!~2%!}Y%!|d%!|G%!|+-!{MAA!{M8CQ!{@6BQ!{34C!{3:B!s>1!zq+C!{-7B!{-:C!{-:B!{-G!{'=!z|S!zw%!zq&0!zk;<!#6J91!#>4$S29O3!sQ&1O2!s^$!#Vl02!#Vl6A!#VbU!#V2;I!sE$!#UPAQ!#TJ,Q!#TE0?O!#6W$Q!#EnZQ!#Ei-B!st&S2:!#74$;!#Ei&!#6?&!s>&<!#Ed%!#Ca+2;!y]&!s;0<O!#Cv,Q1eQ2;Q!#CU'Q1hQ2<Q!#C>P2;Q2<!#C>&!#B93!#Bx9!#BsE!#BgK!#BXK!#BIK!#5eJ@f?O4f>!zy%=!#5h~!#5hd!}$2!u1$O!#5znH!#5z7J!#5z6I!#5z4J!#5z9I!#5z9JO!#5z5IO!#5z8J!#5z9I!#5z~!#5z4S2>!#=v&?2E!#61$?!#=vB6O2S2?Q!#=lA!#5-~!#5-$@O!#5-nC!st&S2@!#4n$A!#5-2!s>&B!#5-4!#Cm&!s;0!#;e&O!#5-'A!#5-1B!#5-RAQ2B!#5-~!#5-~9!#4qJBfAO4f@!#CX~!#CXh!#4n1!u-$O!#4nnJ!#4n7L!#4n6K!#4n4L!#4n9K!#4n9LO!#4n5KO!#4n8L!#4n9K!#Cj~!#Cj??!#Cj627Q!#CG'?!#CG7?!#CG8!s@$4!s@'!#CNI!#5#bEO!#5#&!s5$<O!#R],!#58eH!t,&S2C!#4x$D!#582!s>&E!#584DO!#585EO!#582D!#581E!#58RDQ2E!#58~!#58k!#4|JIfHO4fG!#Bo$F!#5#~!#5#s!u1$O!#5#nQ!#5#7S!#5#6R!#5#4S!#5#9R!#5#9SO!#5#5RO!#5#8S!#5#9R!#Bo~!#Bo6G!#Bo&@2E3!s2$@!#Bo@?f6O2!#BlE!#4LbFO!#4L/=O!#4LpI!t,&S2H!#44$I!#4L2!s>&J!#4L4IO!#4L5JO!#4L2I!#4L1J!#4LRIQ2J!#4L~!#4LX!#47HKfJO4fI!#B5~!#B5w!u-$O!#44nS!#447U!#446T!#444U!#449T!#449UO!#445TO!#448U!#449T!#B5~!#B5?@!#^y:?f9O2!#B<%!#mm&!w-$?O2!#BH$vQ1EQ1v!#g%$K!wa&!sR+3!sR'!#B^-I!sL35!sL'!#Bj4I!#Bj+!#4}VKO!#4}/BO!#4}pN!t,&S2L!#4e$M!#4}2!s>&N!#4}4MO!#4}5NO!#4}2M!#4}1N!#4}RMQ2N!#4}~!#4}B!#4iJRfQO4fP!#Az$O!#4l~!#4ls!u1$O!#4lnZ!#4l7\!#4l6[!#4l4\!#4l9[!#4l9\O!#4l5[O!#4l8\!#4l9[!#Az~!#Az6P!#Az&A2E4!s2$Af1!vp$!~06!#3w07O!#3w%6!|W&I!#4n$QO!#B=-!~t51!#3wCLO!#3w/CO!#3wpO!t,&S2R!#3_$S!#3w2!s>&T!#3w4!#GP&!s;0!#:B&O!#3w'S!#3w1T!#3wRSQ2T!#3w~!#3w/!#3bHTfSO4fR!#AM~!#AMw!u-$O!#3_n\!#3_7^!#3_6]!#3_4^!#3_9]!#3_9^O!#3_5]O!#3_8^!#3_9]!#AM~!#AM?Af0!va3!#3P2:O!#3P%9O!w>>!#y^'UO3!~4$zQ1}O2!uZ$EQ11!#4+$V!um'NQ1Of3Q1P!}<&Rf3Q!$Ms$!#3G$1!sO05!sO/5!sO0!#4y$!#P,3Xf6!#4`+QO!#4`/HO!#4`05!#4`aT!t,&S2W!#4H$X!#4`2!s>&Y!#4`4XO!#4`5YO!#4`2X!#4`1Y!#4`RXQ2Y!#4`u!#4LJ[fZO4fY!y8%Z!#4O~!#4Os!u1$O!#4Onc!#4O7e!#4O6d!#4O4e!#4O9d!#4O9eO!#4O5dO!#4O8e!#4O9d!#A0~!#A06[!#A0&B2G!$6m$Bf!~r14!~r/4!~r&S2\!u3&!#@V$!uT+Nf1!$]N$!vU/f!s6%S2]!s6&1!s6&^O2pB1000S2_!vV$^!sG&0!uy&!s},!#P2%!s]$`!s[%Q2`!t1,!vk&2]!sy'g00KO!t\%f!$DW$!|^%!}6%000i2C2b!v%%Ci2D2b1!s2$DS2a!uM&2_!v0$C!s+$DS2bf0Q1Of6!$?n$2c!v3&6!$?X$2df1!yB/2c!xN/2d!uI+!yc-7!v{&!xv1Rf7!sy$!s>,8!#6q/8!#6q+SO!#6q/JO!#6q07O!#6q`V!t,&S2e!#6Y$f!#6q2!s>&g!#6q4fO!#6q5gO!#6q2f!#6q1g!#6qRfQ2g!#6qf!#6`H]f\O4f[!#D-~!#D-w!u-$O!#6]ne!#6]7g!#6]6f!#6]4g!#6]9f!#6]9gO!#6]5fO!#6]8g!#6]9f!#D-~!#D-:f0!uT,9!~N::!~N/Xf;Q1KQ2e!};&MO!~31:O!wd%!#^a'Xf<!~p,WO!~p0N!sc2;O3!#^|4Xf>!sg,Y!sg1P!sg2=!sg'!#_?Q!#3n?]!tB&S2h!#3V$i!#3n2!s>&j!#3n4iO!#3n5jO!#3n2i!#3n1j!#3nRiQ2j!#3n~!#3n0dfcO4fb!#CP$k!#3q~!#3qs!u1$O!#3qnl!#3q7n!#3q6m!#3q4n!#3q9m!#3q9nO!#3q5mO!#3q8n!#3q9m!#CP~!#CP6l!#CP&E2E5!s2$E!#]ZBXf@!~U,[O!~U0RO!~U1?O3Q!#]kL!~K@^!t8&S2m!~3%n!~K3!s>&o!~K5!wb'!s;0oO!~K3n!~K2o!~KSnQ2o!~KR!~6IffeO4fd!#>~~!#>~w!u-$O!~3on!~38p!~37o!~35p!~3:o!~3:pO!~36!yO'!~33p!~3:o!#\-~!#\-?E!#\-<XfCQ1KQ2m!|m&UO!}p1BO3Q!#[t'!}L=_O!}L'pf2O3S2q!}L3!s>&r!}L5q!}L7r!}L4q!}L2r!}L+1Q!#]I/!tt=`!tt+sf3O3S2t!tt3!s>&u!tt5t!tt7u!tt4t!tt2u!tt&!#^o4!tu=b!tu+vf5O3S2w!tu3!s>&x!tu5w!tu7x!tu4w!tu2x!tu0!#`=0!#5KH!u7/c!u7+yf6O3!u+'!s3$!$p,'2z!#]?[mflO4fk!sm%{!#5`~!#5`s!u1$O!#5`nu!#5`7w!#5`6v!#5`4w!#5`9v!#5`9!yv'!s;0vO!#5`8w!#5`9v!#@m~!#@m6|!#@m&F2G!#5o$Ff!}BIa!{1+}f4O3S2~!}B3!s>%30!}B5~!}B630!}B4~!}B130!}B&S31!vY,8!#?cKwQ2xO4f4!y}%!|_IlfkO4fj!|_$3!%@]$L0S3!tF%!s]'!#Nn$7!z9,Q15!s~0!zQ+0i2G!$p71!s%%Gf6i2H1o!#LH$H00021!#_:$i2I1e!ww$IQ2zQ2{f0O6!zz'1O1f5fkO3Q!ta,2!ta32!ta:!s>,!}^3!sC&1f0!ty3G12G!u57!y-$!se1!yd$Gi2J1n!s1$JS34!sM02!t7/!s2%!s8,g00LMS35!s5%5f2f0O2S36i2K1a!vD%G0002002012K12Gn0112J!s:%1012J!vS$G!s+$Ji2L5skipnp?1!u-$L!t<$2Q12i2M1m!tp$M!tv%!s@+Q12!ti%=f3f0f1O2O1!t430!t-$M!t4'N3add!t2'NS37Q1BQ12feQ1>g00LmS38f0O1Q1>i2O1z!su$O0003!su&!s'$!|g$f8O2!x}4!#d{$I!#9rVdO!}g&39!#cG$!}\$!s3%S3:O4f6!|$OnfmO4!#7Z$f1!zP,2O1Q3:fm!zQ|1!zQL!z,=Q!yn&!s8%!s>5g00MQ!xl$Q36O3!z,WP6first!z-+PQ!xz+fQ1>Q!xu+!xp?9!xpqe!xp+;f8O3S3<!xs'!s6$!$|o&!xpKofnO4fm!xp$2!xp2<fo!#7F%!tV6f!tV&f9O3fp!sN2`!sN,g!sN':!sN11O1f:fpO3g00N1S3=!t48i!ud+>f<O!t0-!#AI~!#AIosfr!#AI'S3?!#ALh{!#AL$S3@!#A:19!#AO6|!#AO49!#A7+S3A!sA0|!#AR99O2S3B!#AU4|!#AU99!#AU9|!#AU~!#AU4i2Q3lit!s5$QQ!y}/!|D%!yn~!ynf!yGG!xs3!|O0sO!}5&FO3S3!%,j79!y54Q3!%,k1!y9%!xa'Q3!%,Z13B!xp7!sl$!xq89!xq~!xq8R3ds!xq%Rg00NM!w<'fq!wF,!#V0&OQ!#a-'jO!#a-/aO!#V<0NO3!}[==!%^{&!yj~!yjY!#4Z<tfs!#N}q|!#N}6!z_0tO!#80&DfGO3S3E!zb6!}c'!sI&F!zp6!$jG$S3G!#OT3Q3F!sB&H!#5+3Q3EO2S3I!#5,3Q3FO2S3J!{?9E!{?9!t8$!#^D~!#^D7E!s4$2!{$,NQ1KQ3>!#[]-!zt-M!zt?<fq!wx&2aQ!$'[$!#PL<k!x%+Kf>O3S3L!#PL1!s>'M!#PL33!$u8&!s;0MO!#PL13!$u2$O2S3N!w%'M!w%$S3Of9!xV/3N!wU/3O!wJ&!x%-!u?=l!u?+Pf?O3S3Q!u?3!s>&R!u?5Q!u?7R!u?4Q!#Re'!yJ4!$iM,!#32~!#32qv!#Z9$S3S!#35m~!#35Cv!wq+TfIO3S3U!#35=!sI&V!#355!$aq9Q3V!#A58Q3!$as6Q3VO!#A47!t/$!#3%8V!#3%~!#3%4!$&A+!{f=n!vs+WfAO3S3!$D+2!s>'!$D+43!$D+63Y!{f4X!{f<!#JK-o!tW&fBO3!{|-!#4:4!u61q!u6+ZfDO3S3[!u63!s>&\!u65[!u67\!u6+S3]!u9'[!u9$S3^f!za-1Q3]!#4#/^!#4#=!u+1r!u++_fEO3S3`!u+3!s>&a!u+5`!u+7!%_T-!w+1eQ3`!zN/!#3l~!#3lo|!#LY$!#3ilp+01E!#3lC|!wa+bfOO3S3c!#3l=!sI&!$Ff4Q3c!#3l:!$Fh9Q3cO!#3l6!$Fj9!t/$!#3l8d!#3l~!#3lF3GQ3H!z]%!#B=%!s3&J!zb<!wH/u!wH&fHO3!uZ-!~h2!|_1w!w|+efJO3S3!$B02!s>'!$B043!$B0+S3h!s>-!$B3&S3i!~U2h!~U0i!~U;!tq1x!tq+jfKO3S3k!tq3!s>&l!tq5k!tq+!vY0!sF+l!y;+!~B~!~Bup+01Cp+01B!#?6$m!~KqK!~KC!tN$!w]+nfUO3S3o!~N>!sI&p!~N6o!~N;p!~N;oO!~N7pO!~N:o!~N;p!~N~!~NF!{L1z!vm+qfMO3S3r!{L3!s>$!{I5r!{IA!#>i-{!t2&fN!},%!{_+!#3%-!te1}!te+sfPO3S3!$%W2!s>%!te&S3u!th-!$%W&S3v!~f2u!~f0v!~f8!tV1~!tV+wfQO3S3x!tV3!s>$!v=+!~K7x!yN+!~K~!~KyIp+01H!~K%y!~KqQ!~KG!%4L'3zf[O3S3{!~K>!sI&!#dq4Q3{!~2,S3}!sB1!#ds,S3~!~;1{!ya'40!s?1!#dx&S41!~W4{!~W,S42!~Z1!#e$,S43O2S44O2S45O2S46O2S47O2S48!~l~!~l/O!w63A!w6'49fS!{=&!{R,!s;-!~T;!su1!%c;&fT!|v%d!~W4!tP4D!tP+:fV!t;&S4;!tS-!s>/<!~?14;!td/4<!~?5!t>4!%Is&S4=fW!uh+!uQ-!tF+!sF4!~#~!~#tOp+01N!~#$4>!~#qW!s|%?O!~&B!$|X'4@faO3S4A!~&=!sI'!%pR4Q4!%x`9Q4!%pT9Q4!%x]6Q4!%pV9!t/$!#=O74!%pX7S4C!}d~!}d+!zw4G!vm&fY!zt?!sU+!%Q<&fZ!sU/g00NkS4D!{0~!{0sR!#93'!{,qZ!#:-FR!vd&S4EfdO3S4F!{&>!sI&G!{&6F!{&;G!{&;F!{&8G!{&;F!{&;G!#ES~!#ES2p+01IQ4D!yPT!yl~!yl9Qp+01PO!$&l&!sH7!&$|+!z0I!&05/!zs%!yS'HQ2!&/|%!zSBY!zS>4HfcO3S4I!s6,0O!zK<!sS&J!s6,!sS0!z<%I!zU;J!zU;I!zU8J!zU;I!zU;J!zU~!zU+p+01HQ!#5D^!z:xP!#;d$4O2S4KQ4K!wC,!%rY%!sF%2Q1r!sA&!z6QP!z6+L!z6KX!z6?LfbO3S4M!s6,!z6>!sS&N!s6,!z66M!z6;N!z6;M!z68N!z6;M!z6;N!z6~8p+01@!#5UV!y}a4>Q4>!y[8N!#55<F!$R'$!ywO4@!yz,FO!#zX01O3Q!#DA54!&=g&4@!yK84B!#D/+!sF%!#B<df~!~QD!~5xNp+01M!~5%OQ4O!wX8M!wX=Ep+01D!}?1!%UZ%!s@%2Q1t!sA&!~iK!%R}'4P!#Lq1!x&2!~}AV!~}?Pf`O3S4Q!s6,!~}>!sS&R!s6,!~}6Q!~};!%hQ9Q4Q!~}8!%hS9!t/$!~}9!%hUofv!~j;!z>xMp+01L!z>%SQ4S!z>8L!z>=Dp+01C!z><C!s`9fz!&L<$!sZ,!%Bz,zO!&L-+Q1x!sJ&!zuEM!zu+T!s;,D!zuTU!zu?Tf_O3S4U!s6,!zu>!sS&V!s6,!zu6!$$F:4!$$F:4!$$F74!$$F:4!$$F:4!$$Fgfu!zm'!zZu!x/$K!zZ%WQ4W!zZ8KO2Q3m!z;8B!z;:yfx!z;<y!z;'x!z;Q!%V?&S4X!s;,C!z;TT!z;?Xf^O3S4Y!s6,!z;>!sS&Z!s6,!z;6Y!z;;Z!z;;Y!z;8Z!z;;Y!z;;Z!z;_fm!#5zJ!yxBKp+01J!yx%[Q4[!yx8JO!#5T;Bp+01A!#5T;A!z?:xfw!z?<x!z?'wO!#W3=o!&ZY$!w}1fo!%5H-!wP/Rfo!%5K-!{+-o!{+0!%k>&S4\!s;,B!{+TS!{+?\f]O3S4]!s6,!{+>!sS&^!s6,!{+6]!{+;^!{+;]!{+8^!{+;]!{+;^!{+Wfl!#617!ziBJp+01I!zi%_Q4_!zi8I!zi=Ap+01@!zi<@!zi:wfv!zi<w!zi'v!zi?n!$\;$!zi2n!zi=n!zi:n!zi0J!zi+`!s;,A!zi2m!ziDR!zi?`f\O3S4a!s6,!zi>!sS&b!s6,!zi6a!zi;b!zi;aO2S4c!zl6bO2S4d!zo9a!zo;b!zoOf[g00OES4e!yD&3yQ3y!z78H!z7=@!$CK&S4f!z72f~O2Q3SO3S4g!yv6v!yv'u!yv?!$yY%O3S4h!yy0m!yy,S4i!y|3m!y|,S4j!z#0mQ1KQ3z!ym,@!ym2l!ym?[p!#zV+S4k!yC23{Q3!tA$l!s?3|Q3|O3S4mQ48O2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2Q1E!w[%O2Q4eQ4fQ4tf}!s1$gQ4sft!s1$hQ4rfk!s1$iQ4qfc!s1$jQ4pfb!s1$kQ4ofN!s1$lQ4n!s|$!t{+!t%&mQ48!s?0|!s?%3}Q47f1!s1$~Q46f0!sU$0Q45Q1!$p{$!w<+b!%WT-25!%Vc$!%W8%4uQ25!sF'!sU'!%W+,4v!%W+%4vQ25f3f2O!%Vx+O`!%Vx>!{1$!$r$%S4w!te&4u!$rz-S4xf0Q!|t$f7O3pB212=!u@$1Q44Q4wQ!sG%dQ1Zf=!sG02Q43fBfHO4!s$Oi2S3Hvd!td$Si2T3Hvl!s3$T!uA%n211!u?$1012!uH&!tC$F!tI%i2U5Hl286!s[$U!s+$F!saKV4Hl3!v6%V!s`QW4Hac!tw%W!s`QX4Hac!uf%X!s`O!sR$Ef;f0f:O7frf1O6fsf2O6i2Y2HR!sF$Yi2Z2HD!s2$Zi2[2HL!s2$[f0O1i2\2H!sz%\f0O1!s03!sP$!t6%!&JY$1Q31g00PCS4y!#6=%8Q1kQ32O3Q3=!s4&!$uO&p-0f0g00PcS4zg00Q@!$r:/!uG&012IS4{g00Q\S4|!$~-&!sX$R8S4}Q2|f0O2!ta5i2]1bn0112]01020101!u2+!vB%]!vB%!s+$!#7_&!vz&!$v=%!vz$!$vQ$!sF$0!$tS$!#5E&=!#<F'fX!#<C%!s5&O!#5N1<O3Q1j!&yh$4~!v;/1!$scHcfbO4fa!#<b%!vk+4{Q4|Q2k!v3&Q4}Q2l!v-8E!v|'1!%OK&!v,,E!s+$Hi2^3G1b!sU$^i2_3G1!&us$_!v5-!z17B!z1-B!xy&2\Q!xt1!u_JZfYO4fX!u_:Z!u_/[!u_8B!xb:B!xb-A!s+$5!s+$4!xbOwQ!x+XQfPO4fO!uK:O!uK/P!uK8A!x+>A!x+%!sN$@!s+$<!s+$6!uO9O!uO5!#?;&3O2!zd$CO1S50!u^VHfGO4fF!u^:F!u^/G!u^8@!u^>@!u^-?!s+$9!s+$8!u^R@!u^$!uVX?f>O4f=!uV:=!uV/>!uV8?!uV>?!uV->!s+$;!s+$:!uVN2?!uOY6f5!%7q&!uO51n!uO-1!$6U~!$6U[50!$-+$!#nU'!$2;g!x/6>!x/>>!x/%!wC'!&lY'AQ!'7Sa3f2O4!'39%51O!$:z~!$:z_!|k$>O!$uLn;!#Pt6f=!$|k6<!%&z4=!#PC8f<!#PB8f=O!#X+4f!&|x&!sh-QQ1ef=!#P98f<!$PN~!$PN4S5!%T0%e!z7'9f4O1Q!y?$!sB+!zc%!{,+7!s+$!#D3$Qi2`4bits!s4$`o").
Qed.

(** (ii) A tiny nth_error/firstn connective, then the EOB fact. *)
Lemma nth_error_firstn_some : forall (l : list nat) n k x,
  nth_error (firstn n l) k = Some x -> nth_error l k = Some x.
Proof.
  intros l n k. revert l n.
  induction k as [|k IH]; intros l n x H;
    destruct n as [|n]; try discriminate;
    destruct l as [|y l]; try discriminate.
  - exact H.
  - cbn [firstn nth_error] in H. cbn [nth_error]. exact (IH l n x H).
Qed.

Lemma code_for_256_lens : forall (lit ls : list nat) (nlit : nat) cw,
  lit = firstn nlit ls ->
  (256 < nlit)%nat ->
  code_for lit 15%nat 256%nat = Some cw ->
  zlens ls 256 <> 0.
Proof.
  intros lit ls nlit cw Hlit Hn Hc.
  unfold code_for in Hc.
  destruct (nth_error lit 256) as [len|] eqn:En; [|discriminate].
  destruct ((len =? 0)%nat || (15 <? len)%nat)%bool eqn:Ez; [discriminate|].
  apply orb_false_iff in Ez. destruct Ez as (Ez & _).
  apply Nat.eqb_neq in Ez.
  subst lit.
  pose proof (nth_error_firstn_some ls nlit 256 len En) as En'.
  unfold zlens.
  change (Z.to_nat 256) with 256%nat.
  rewrite (nth_error_nth ls 256%nat 0%nat En').
  cbn. lia.
Qed.

(** (iii) The accept transport: guard at (tnone, zlens) => machine site. *)
Lemma accepts_transport : forall ty (L : list nat) root0 lensM codes t0M o,
  Gap7Strict.build_accepts_b ty L root0 = true ->
  codes = Z.of_nat (length L) ->
  0 < codes ->
  arr_eq_on lensM (zlens L) 0 codes ->
  it_model ty lensM codes root0 t0M = Some o ->
  o_ret o = 0.
Proof.
  intros ty L root0 lensM codes t0M o HB Hcodes Hpos Hag HM.
  unfold Gap7Strict.build_accepts_b in HB.
  destruct (it_model ty (Gap7Strict.lens_of_list L) (Z.of_nat (length L))
              root0 tnone) as [o0|] eqn:E0; [|discriminate].
  apply Z.eqb_eq in HB.
  rewrite (it_model_lens_ext ty lensM (zlens L) codes root0 t0M Hpos Hag)
    in HM.
  pose proof (it_model_tbl_ext ty (zlens L) codes root0 t0M tnone) as T.
  rewrite HM in T.
  rewrite <- Hcodes in E0.
  change (Gap7Strict.lens_of_list L) with (zlens L) in E0.
  rewrite E0 in T.
  destruct T as (Tret & _ & _). lia.
Qed.

Set Printing Width 2000.
Print Assumptions strict_extract.
Print Assumptions code_for_256_lens.
Print Assumptions accepts_transport.
