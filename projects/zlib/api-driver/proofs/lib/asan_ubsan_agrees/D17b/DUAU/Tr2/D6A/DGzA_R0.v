(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G2, the gzip RECORD path): image-free kit lemmas the record walks share, closed (no
   Section), so every walk file cites them with its own Section's facts:
   - the record's hull [G, G + 72) apart from each of deflate()'s regions of at least 9 bytes, from
     DeflApiF6a.gzx_apartA's per-cell facts (no gap between the eight cells holds 9 bytes);
   - the flags byte as the code computes it (U: D6U/Defl6x_1.gzx_flags_mach), and its model (deflate_gzip_header_g's);
   - the low byte of a time / length field (U: Defl6x_1.land255_mod and the shift forms). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel DSLayout ZSLayout SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflApiF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DGzA_R0 () := KReplay.lz_vm "##?HI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?2!sD=8positive01!sKG!spH3C4!tw&5Lists4List2In!uT,4Init9Datatypes4prod00K!sFA1C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23D6A:DeflApiF6a;gzx_rcellsAC9!t0Z2E16MemRel<disj_franges!uH=list!vl/!sF81!x`<3add!vm25Logic2or00!s@9eq!w%/!y=61!s^85False!z<@tC!s_77f_equal!sC86eq_indI!y@'9micromega:ZM!s1';!t8%!wO$!uL4!vK30K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!ul$!u@;uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!{/;1!va=bool!#3R>!sF$1!tZA=!tZ0C!yQ<4findC=!#4Ek7DGzA_R03FXG9disj_linDK!~G;1!{Y@2!{;F8!xkI3!y]E!#4z<6option02!~g9or_i!xX;or!u<8!#3%:2!uDD5Psatz06!sOK!uL=3nat!sEC1!u2N!x:A3!x:F6!wkE3".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* a range disjoint from a franges list misses each of its ranges *)
Lemma disj_linD : forall (F : franges) a n b k, disj_franges F a n -> In (b, k) F -> 0 < n -> 0 < k ->
  a + n <= b \/ b + k <= a.
Proof using .
  intros F a n b k H Hin Hn Hk. destruct (Z_le_gt_dec (a + n) b) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec (b + k) a) as [L2|L2]; [right; exact L2|]. exfalso.
  apply (H (Z.max a b)); [lia|]. clear H. induction F as [|[lo len] F IH]; [destruct Hin|].
  destruct Hin as [Hin|Hin]; cbn [in_franges]; [injection Hin as -> ->; left; lia | right; exact (IH Hin)].
Qed.

Lemma disj_sub1D : forall (F : franges) b k a n, In (b, k) F -> disj_franges F a n -> disj_franges [(b, k)] a n.
Proof using .
  intros F b k a n Hin H x Hx Hb. apply (H x Hx). destruct Hb as [Hb|[]]. clear H Hx.
  induction F as [|[lo len] F IH]; [destruct Hin|].
  destruct Hin as [Hin|Hin]; cbn [in_franges]; [injection Hin as -> ->; left; exact Hb | right; exact (IH Hin)].
Qed.

(* the record's hull [G, G + 72) misses a range of at least 9 bytes the eight cells miss *)
Lemma gz_hullG : forall G b k, 9 <= k ->
  (forall o w, In (o, w) gzx_rcellsA -> disj_franges [(b, k)] (G + o) w) -> G + 72 <= b \/ b + k <= G.
Proof using .
  ltac2:(KReplay.run1z (kr_t_DGzA_R0 ()) [] "#${=p%1p%2p%3p%4p%5p'2g0000S10Q!s%$g000NS11g000jS12g001HS13g001mS14Q14g002RS15O1O1S16O1S17O1S18f0O2S19!so+37S1:g003NS1;!s<%O2S1<g003nS1=!s9%f1f0O4g004NS1>O3S1?g0060S1@g007@S1AQ1<Q!sU+5f4O4S1Bg007`S1CQ1<O1S1DO3g008@S1Ef6f2O2f1O3pB1000i201wpB1120i211o!s1$1!su%Q1?f3f2!tS$3Q1@Q!t<26f5O4S1FQ1DO3Q1Ef7f2O2S1Gf1!t?%]S1Hg0097S1I!s`/g009QS1JQ12Q!vC%KO4S1L!t%,3f2O4S1MO3Q1HQ!sd1!s\$4!s_&NO1S1OQ1OO4S1PQ!sXA4Q13!s+$!wf$!wj%QO1S1RQ!tP%S!sgE!sj%!sg+O1S1T!tM&U!sdEN!sZ'V!t@&W!sZBQ!sU%X!t1&Y!toK!tr1O1S1Z!si&[!vCHN!s_,\!ty&]!s_$g009oS1^O2!s$/g00:LS1_Q1Jf3O2f1!t''!xB-4f3O4S1`!sj$:hS1a!sH$0!s+$!{j&Q10f0f0i221pi231zn2001122000120123123i241epB0124S1b!t2$Bf0O6!tB$0Q1Kf4O3Q!t,=1!s{7!sv'c!sv$Ff1!sv,Jf6O3!s3,7!u7$;ES1d!s8%!s+$!|+4=f<O4S1e!|++>f0O2f8!sq,Kf9O3Q!vS%:O2!}G'51D!}<$5!ta$1!t%6<f;O4S1f!t%+=Q1JO2f7!t&/8O3S1gQ!ts&K!ts9?f>O4S1h!sp$S1iQ1Ef@!ss%0!tj+1O2S1j!tb-!sp7>f=O4S1k!sp&lQ1Ef?!sp$Q1KO3Q1Cg00;aS1mO1g00<MS1nQ!s3'mS1oQ10!s3$=KS1p!s3+iS1qg00>MS1r!s;'?8S1sg00?WS1tQ1tg00@7S1ug00@WS1v!#3h$ABS1w!wg%O2S1xg00AeS1yQ!s<&KO2S1zO4g00BLS1{O7g00BlQ!t6&Q1uO2S1|g00CNf0f2g00D@S1}g00DZS1~g00E:S20O2!w:$!s6$Zf0f2O2Q20O3dg00FF!yJ&1O3O4S21i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!wG%!tz$f0i297__arith!sD$9S22!wU$5f9f0f1O7i2:2H0!s:$:!s@&8f0f5O7!s:%f0O1!sa$!s0-i2;3Hin!sG$;f!uo$!~x+PQ1`!#31/S!s73U!s73W!s73Y!s73[!s73]!s7&!#3Y1!tV1B!tV3B!tV3B!tV3B!tV3B!tV3B!tV3B!tV4!{i&5O2f0!t]-FO!#3g-b!s:$!{p'7f6O4S23!#4A-O!#3I$!sX+c!sX08f7O4S24!#3{-O!#30-O!#30$!~%%O!~%'!}d%f0O2f:!sR/;O!}p'<!#3\&!#3W3!}V'OO2!t&%!sc':O3S25!t:4!~K1Af@O4S26!~K%27Q1EfB!ss%0O3Q!#33C@f?O4S28!sf&9Q1EfA!sf$Q1OO3Q1C!~y$Q!#3%%Q!~|&Q!~w&Q1q!}],sQ!~c$Q1uQ!~Y$Q1xQ!~D,OO2S2:O4Q1{O7Q1|Q2!{^%6!|~%!|u1!u6$!|j';!|P&;!|j%!|d0:f0f7!|d?!|]8S!yN&!zt/F!zt3F!zt3F!zt3F!zt3F!zt6!tC-23!tC2!s72W!s73Y!s73[!s73]!s7&^!|747!|7/SQ2!#<x0b!u{$!xt'9f8O4S2<!|7%g!|,1!sN-:f9O4S2=!|,/R!{Y/R!{Y%!zq%R!zq&!zT&!|,$<!sR,Kf=O!|,'>!|,;!zP+RO2!t&%!sc'<O3S2>!#<DACfBO4S2?!{E&@Q1EfD!ss%!|,HBfAO4S2A!sf&BQ1EfC!sf$!#<:$!#8F'=!zZ6<f0f9!zZTU!wq&!y+/4!y+34!y+34!y+34!y+4!t0/<!t03<!t03<!t03<!t03<!t00!x7&9!z4/UQ2!xQ$!z4/U!v{,;f:O4S2C!z4$25!z41UQ1f!y}/T!yQ/T!yQ%!xi%T!y}'!xL%!y}$>!sR,Of?O!y}'@!y}<!xH'TO2!t&%!sc'>O3S2D!#7+AEfDO4!y:&EQ1EfF!sp%!yzHDfCO4S2!#N{$S2GQ1EfE!sf$!#7%$!#5V'?!yz6>f0f;!yzTW!w_&!x_/=!x_3=!x_3=!x_2!su/C!su3C!su3C!su3C!su-!wf&;!yT/WQ1f!yT3WQ1e!yE%>!yE1WQ1k!yE/V!xq/V!xq%!x1%V!yE'!wo%!yE$@!sR,KfA!yE+B!yE<!wk'VO2!t&%!sc'@!t7,!#4A9GfF!yB+HQ1EfH!sm%!yBHFfE!sc+IQ1EfG!sc$!#4;1A!y?6@f0f=!y?TY!wJ&!x7-!s72]!s7&^!y+4YQ1e!sb3e!sb3e!sb+!w:&=!xq/YQ1k!xq3YQ1h!xq%D!xq1YQ28!xq/X!xE/X!xE%!w`%X!xq'!wF%!xq$B!sR,OfC!xq+D!xq<!wE'XO2!t&%!sc'BO3!#35AIfH!x4+JQ1EfJ!sm%!xqHHfG!sc+KQ1EfI!sc$!#321C!xq6Bf0f?!xqT[!wJ&!w|/k!w|-!sO/h!sO3h!sO&!vl&?!xK/[Q28!xK3[Q26!#H|0@O!#H|1[Q2A!xU/Z!x%/Z!x%%!wD%Z!xU'!w&%!xU$D!wp/E!xU+F!xU<!w%'ZO2!t&%!sc'D!xUDKfJ!wp+LQ1EfL!sm%!xUHJfI!sc+MQ1EfK!sc$!xU2E!xU6Df0fA!xUT]!wT&^!xB0]Q26!s<$!vF&A!x//]Q2A!x/3]Q2?!#[H0B!x/3]Q2!#Zs/\!w[/\!w[%!vv%\!x/'!v\%!x/$F!sR,KfG!x/+H!x/<!v['\O2!t&%!sc'FO!#7QBMfL!wJ&Q1EfN!sj%!x+HLfK!s`-M!s`$!#7K1G!x%6Ff0fC!x%K^!w],CO2f0n010!s#%!sL,n20!s<'2110!s3&!sF?1!sF31!sF~!sFz!v4&!#d<$Fe!wc&2!|]'NQ1Ef9f4O2f3f8f7f1g00HFS2O!{@&24!#Gf&Q1}!s7%O2O3Q1:!sD'NO3ef0!x[$!#S#0g00H`S2PQ10f1O2Q!#_#+I>S2Q!#S38!#SJ?!#SD$8O2S2Rg00IbS2Sg00JIS2!#Fx$5O2S2U!#S_%g00JlS2VQ1t!#TLH!s`+O8!#TC:i2<4__x1!w=$!}}%9!{i%!|~'<f!#Y1$2!sW$9O9i2=2Hw!s4$=!s+$!|9%!#4e$!x-%!#oA+Q1HQ11Q1EQ1Gf1O2f6O2!s7%f6f!uT$WQ1GO2!~A0!s+%1f!#fu$KQ!x'+1LQ1LO!#9~-P!s73S!s73U!s73W!s73Y!s73[!s73]!s7&!#^{3!yX$1L!yX-1LQ1>O3!#AC&!uq%Ef5!#dO$2X!#bE$4!u|+4f3O2Q2XO2!#l?$OQ1Og00KNS2Y!se,6!se&Z!se%!vW$[!sh&5f4O2S2\Q2ZO2S2]!u--LQ1PO3S2^!vP1!s:$_!vS1P!vS3P!vS3P!vS3P!vS3P!vS3P!vS4S2`O2S2aO2Q2[g00KjS2bQ2^Q2aQ2OQ2_Q2`!vu'PO2O3O3S2ci2>2H!zb%>Q2]Q2c!s2%!#:+$:!uN'!w>66!#]3%d!s-&ef5!wA%2\Q2d!w;$2Q1R!y|$!w6-7!w6&f!#i8$2gf6O2S2h!s`$WQ2fO2S2i!w01SO3S2j!w01!s:$k!w01!s:$l!w31S!w33S!w33S!w33S!w33S!w32S2mO2S2nO2S2oO2S2pQ2h!u\08!v3&q!#_{$7O2S2r!yl&7!uh%sQ2qO2S2tQ2pQ2rQ2bQ2jQ2o!s/$kQ2n!w|$lQ2m!w|'S!w|%O3S2u!#;3$Q2tQ!s2'f1O6S2vi2?2H!#;t$?Q2iQ2v!s2%!#>z$:!vI'!x?67Q1RO2S2w!{p%!#3U%2WQ2w!x<$3Q1TQ1O!u^3!x<$x!sZ%!u^$y!s]$sQ2xO2S2z!x91UO3S2{!x91!s:$|!x91!s:$}!x91!s:$~!x<1U!x<3U!x<3U!x<3U!x<0S30O2S31O2S3!s5$3O2S34Q2y!u_09!x?%35!x?%8O2S36!x?&8!un$37Q35O2S38Q34Q36!se0:!vz%39!vF%9O2S3:!se&9!st%;Q3!s=$<!se$:!xu${Q33!s/$|Q32!s/$}Q31!y/$~Q30!y/'U!y/'O3S3=!~'&3<Q!s2'f2O6S3>!yJ&38Q!s2'!s?%?i2@2H!#y8$@Q2zQ3?!s2%f2!yJ,U!yJ88Q1TO2S3@!{N+!xk&3@!yJ$4Q1V!~`39!yJ%3A!v&%!us$BQ11Q37Q3AO2S3C!yJ1WO3S3D!yJ1!s:$E!yJ1!s:$F!yJ1!s:$G!yJ1!s:$H!yM1W!yM3W!yM3W!yM-S3IO2S3!u=$KO2S3LO2S3MO2S3NQ3B!xi3!yP$O!vA%!xR$P!ue$;Q3!s@$QQ3NQ3P!s\0;!yG&R!vC%:O2S3S!yG&:!sk%TQ3!sI$U!se$S!se0<!w^&V!tC%;O2S3W!se&;!st%XQ3VO2S3Y!se$WQ2bQ3DQ3M!s/$EQ3L!s/$FQ3K!s/$GQ3JQ2OQ3HQ3I!z7'W!z7,O3S3Z!#3}%3YQ!s2'f3O6S3[!zR'UQ!s2'!s?%\!zR'QQ!s2'!s?%]i2A2H4!s9$AQ3CQ3]!s2%f3!zR,W!zR89Q1!uO$^!yv+!ys'!x+$f5Q1X!#4v2:!zR&_!}V-`!wk'_O2S3a!zR1YO3S3b!zR1!s:$c!zR1!s:$d!zR1!s:$e!zR1!s:$f!zR1!s:$g!zU1Y!zU3Y!zU+S3hO2S3iO2S3jO2S3kO2S3lO2S3mO2S3nQ3`!yz3!z>$o!y;%!y+$p!uk$TQ3oO2S3qQ3nQ3p!yq3!z5$r!vI%!yq$s!s\$XQ3rO2S3t!s\$s!s\0=!zO&u!t:%<O2S3v!zO&<!sk%wQ3uO2S3x!se$v!se0>!xB&y!tC%=O2S3z!se&=!st%{Q3yO2S3|!se$z!zs$bQ3m!s/$cQ3l!s/$dQ3k!s/$eQ3j!s/$fQ3i!{?$gQ3h!{?'Y!{?/O3S3}!#5t%3|Q!s2'f4O6S3~!{Z'xQ!s2'!s?$40!{Z'tQ!s2'!s?%1!{Z'qQ!s2'!s?%2i2B2H!#Ij$BQ3aQ4!#=^$Bf4!{Z,Y!{Z8:Q1XO2S43!#3k'!z{&43!{Z$6Q1Z!{Z3;!{Z%44!#3i+45!xm&44O2S46!{Z1[O3S47!{Z1!s:$8!{Z1!s:$9!{Z1!s:$:!{Z1!s:$;!{Z1!s:$<!{Z1!s:$=!{]1[!{]&S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EQ45!{&3OO2S4F!#5u+4G!{&&4FO2S4HQ4EQ4G!{&3RO2S4I!vO%<O2S4J!s\$wQ4IO2S4K!s\$J!zy3TO2S4L!t:%=O2S4M!s\${Q4LO2S4N!s\$M!s\0?!{W%4O!t:%!u[$P!{W&>!sk%QQ4!u;$R!se$!#950@!x~&S!tC%!v=$T!se&?!st%UQ4SO2S4V!se$TQ2bQ47Q4D!s/$8Q4C!s/$9Q4B!s/$:Q4A!s/$;Q4@!s/$<Q4?Q2OQ4=Q4>!|G'[!|G1O3S4W!#7k%4VQ!s2'f5O6S4X!|b&4RQ!s2'!s?%Y!|b&4NQ!s2'!s?%!#9K$>Q4KQ!s2'!s?%!#9K$:Q4HQ!s2'!s?%\i2C2H6!s9$CQ46Q4!#9]$Cf5!|b,[!|b8;Q1ZO2S4]!#5u'!|'']!|b$7Q1\!#@j2<!|b&^!#5s+4_!yo'!zm$`!|b1]O3S4a!|b1!s:$b!|b1!s:$c!|b1!s:$d!|b1!s:$e!|b1!s:$f!|b1!s:$g!|b1!s:$h!|e&iO2S4jO2S4kO2S4lO2S4mO2S4nO2S4oO2S4pQ4_!|/3!zP$q!#83+4r!|/'qO2S4sQ4pQ4r!|/3!|e$t!#8&+4u!|/'tO2S4v!s\$u!|/3!|e$w!t:%!{9$xQ11Q4QQ4wO2S4y!s\$x!{~3!|e$z!t:%!{~${!s\$UQ4zO2S4|!s\${!s\0A!|\&}!t:%@O2S4~!|\&@f?O2Q4}O2S50!sb$~!sb0B!y\%51!sb%AO2S5!#WH&Af@O2Q51O2S53Q4pQ52!|h$aQ4o!s/$bQ4n!s/$cQ4m!s/$dQ4l!s/$eQ4k!s/$fQ4j!s/$gQ4i!}F$h!#_i+1]!}F3O3S5!#B5$BQ53Q!s2'f6O6S5!#9r$AQ50Q!s2'!s?%6!}a'|Q!s2'!s?%7!}a'yQ!s2'!s?%8!}a'vQ!s2'!s?%9!}a'sQ!s2'!s?%:i2D2H!sk%DQ4`Q5!#f7$Df6!}a,]!}a8<Q1\O2S5;!},+!}&&5;O2O2!#^r&0Q1AQ1mg00LDS5<g00M0S5=!$Af$MYS5>!s1%NBS5?Q!s%'g00NaO1O1S5@O1S5AO1S5BO2S5CQ!sc$Q!s^$Q5AO2!s1'@O2S5DO3O3g00O@S5EO2S5F!tN%Q5<!s_1?Q5BO1S5GO2S5H!sB'CQ!sh%Q!sc%I!sc=GO1S5JO2S5K!sB'H!sc1L!sc'F!s/4!su5JO1S5MO2S5N!sB'K!su1O!sc'I!s~=!t~>MO1S5PO2S5Q!sB'N!t/1R!s~=L!tJO!unPPO1S5SO2S5T!sB'Q!te/!tGOO!u7~!u7&!wKbSO1O2!s<'T!u^7!u1}R!snO!viS!#mq$!#5L2!s$~!s$8!#oA,OlQ10Q!#oD$!#hZ$!s2%3O2O4!$CZ'!#oM8g00PJS5U!#oiSg00PnS5V!xM$!s+$2U!#o}&\O2O3S5WQ1zO3Q2SQ!#oz%!$[`%2S5X!$D`'!#or>!t+&X!sf'3!sf+YO3S5ZQ2SQ5W!#p8&7Q!#po&!#r09!u\VQ!uW9Z!uW%[Q2:!uW%!uGK!u%%[!u%~!u%;X!u%%\!u%Z\!u%~!u%;V!u%%]!y]+!u%Q]!u%~!u%;T!u%%^!w+Z^!u%~!u%;R!u%%_!w+Z_!u%~!u%42:O3S5`!v|Z`!v|~!v|5xO3S5a!vtZa!tyL!st@2R!st$Y!tI'!sr'!uV]!yN,!$j/-7!$iD'5bO2!ugV!$$~+7O8!s$3!$%8:pB012<i2E4__x!#]a$Ei2F4__x!#n'$!$aT$!s%%!#ID,!#:@$S5c!#ID$1!#}h'1f2O2Q5cO!$;I&!sX'1!#M{%!#z&$!sL$!sX%2f3O2Q5d!sX42!#O9$5e!sX%3!sX+3f4O2Q5e!sX43!#PI$5!#zW$!$#N/5O2Q5f!sX44!#QY$5g!t2%5!sX+5f6O2Q5g!sX45!#Ri$5h!t2%!$'X-7O2Q5h!sX-2e!#p}&1Ef7f8O2!#|e%!sF'g!#iq&1Ef8f9O2Q2!tr&1Q18!#Wv$!tJ&f9Q5b!#X2+1Ef:f;!#a~$!$+m,!s+S12<!s+$E!s+$Ff0f<f=f>f1f2f3f4f5f6f7f8f;O<!$/$$!s+$D!s+$C!s+$B!s+$A!s+$@!s+$?!s+$>!s+$:i2G2LL!s2$Gi2H1H!yl$Hi2I2Hk!s2$Ii2J1!s1%Ji2K1b!s1$Ki2L1G!s1$Lo").
Qed.

Section Hull.
Variables (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K : Z) (L : ABase.alayout)
          (G E N C : Z) (h : gz_header).
Hypothesis HGA : gzx_apartA S p zp ds sp K L G E N C h.

Lemma gz_hull_regG : forall b k, 9 <= k -> In (b, k) (gzx_regionsA S p zp ds sp K L) -> G + 72 <= b \/ b + k <= G.
Proof using HGA.
  intros b k Hk Hin. pose proof HGA as (AG & _). apply gz_hullG; [exact Hk|].
  intros o w Ho. exact (disj_sub1D _ _ _ _ _ Hin (AG o w Ho)).
Qed.

Lemma DGS_lG : G + 72 <= S \/ S + 5968 <= G.
Proof using HGA. apply (gz_hull_regG S 5968); [lia | unfold gzx_regionsA, ds6a_SIZE; cbn; tauto]. Qed.
Lemma DGZ_lG : G + 72 <= p_strm p \/ p_strm p + 112 <= G.
Proof using HGA. apply (gz_hull_regG (p_strm p) 112); [lia | unfold gzx_regionsA, zsl_SIZE; cbn; tauto]. Qed.
Lemma DGF_lG : 9 <= K -> G + 72 <= sp - K \/ sp - K + K <= G.
Proof using HGA. intros HK. apply (gz_hull_regG (sp - K) K); [lia | unfold gzx_regionsA; cbn; tauto]. Qed.
Lemma DGP_lG : 9 <= ds_lit_bufsize ds * 4 ->
  G + 72 <= p_pending_buf p \/ p_pending_buf p + ds_lit_bufsize ds * 4 <= G.
Proof using HGA. intros H9. apply gz_hull_regG; [exact H9 | unfold gzx_regionsA; cbn; tauto]. Qed.
End Hull.

(** * The flags byte (DeflateGz.deflate_gzip_header_g's), and as the code computes it *)
Definition gzr_flags (h : gz_header) : Z :=
  (if negb (gzh_text h =? 0) then 1 else 0) + (if negb (gzh_hcrc h =? 0) then 2 else 0)
  + (match gzh_extra h with Some _ => 4 | None => 0 end)
  + (match gzh_name h with Some _ => 8 | None => 0 end)
  + (match gzh_comment h with Some _ => 16 | None => 0 end).

(* snez of a loaded int (lw sign-extends) (U: Defl6x_1.snez32) *)
Lemma snez32A : forall v x, x = v mod 2 ^ 32 -> -2 ^ 31 <= v < 2 ^ 31 -> (0 <? szwrap 32 x mod 2 ^ 64) = negb (v =? 0).
Proof using .
  intros v x -> Hv. unfold szwrap. change (32 - 1) with 31.
  destruct (Z.ltb_spec 0 (((v mod 2 ^ 32 + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) mod 2 ^ 64)) as [H|H];
    destruct (Z.eqb_spec v 0) as [Ev|Ev]; cbn [negb]; try reflexivity; exfalso;
    revert H; Z.div_mod_to_equations; lia.
Qed.

(* a pointer field is nonzero exactly when the record has the buffer *)
Lemma gzx_buf_nzA : forall o E0 n m, gzx_bufA o E0 n m -> 0 <= E0 ->
  (0 <? E0) = match o with Some _ => true | None => false end.
Proof using . intros [l|] E0 n m H HE; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst E0; reflexivity]. Qed.

Lemma gzx_str_nzA : forall o P m, gzx_strA o P m -> 0 <= P ->
  (0 <? P) = match o with Some _ => true | None => false end.
Proof using . intros [l|] P m H HP0; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst P; reflexivity]. Qed.

Lemma gzx_flags_machA : forall h E0 N0 C0 hc tx,
  hc = gzh_hcrc h mod 2 ^ 32 -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  tx = gzh_text h mod 2 ^ 32 -> -2 ^ 31 <= gzh_text h < 2 ^ 31 ->
  (0 <? E0) = match gzh_extra h with Some _ => true | None => false end ->
  (0 <? N0) = match gzh_name h with Some _ => true | None => false end ->
  (0 <? C0) = match gzh_comment h with Some _ => true | None => false end ->
  gzr_flags h mod 2 ^ 8 =
  Z.lor (Z.lor (Z.lor ((if 0 <? szwrap 32 hc mod 2 ^ 64 then 1 else 0) * 2 ^ 1)
                      (if 0 <? szwrap 32 tx mod 2 ^ 64 then 1 else 0))
               (Z.lor ((if 0 <? E0 then 1 else 0) * 2 ^ 2) ((if 0 <? N0 then 1 else 0) * 2 ^ 3)))
        ((if 0 <? C0 then 1 else 0) * 2 ^ 4) mod 2 ^ 8.
Proof using .
  intros h E0 N0 C0 hc tx H1 R1 H2 R2 HE HN HC.
  rewrite (snez32A _ _ H1 R1), (snez32A _ _ H2 R2), HE, HN, HC. unfold gzr_flags.
  destruct (gzh_text h =? 0), (gzh_hcrc h =? 0), (gzh_extra h), (gzh_name h), (gzh_comment h); reflexivity.
Qed.

(** * Low bytes (U: Defl6x_1.land255_mod, szwrap_low8, low8_of32) *)
Lemma land255_modA : forall x, Z.land x 255 mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

Lemma szwrap_low8A : forall x, szwrap 32 x mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. unfold szwrap. change (32 - 1) with 31. Z.div_mod_to_equations. lia. Qed.

Lemma low8_of32A : forall v, (v mod 2 ^ 32) mod 2 ^ 8 = v mod 2 ^ 8.
Proof using . intros v. Z.div_mod_to_equations. lia. Qed.

End FXG.
