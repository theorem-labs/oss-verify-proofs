(*                           (round B of the 1.4 top,           s2: the M0J/IRep cure): rt14 REPLACE; zlib 1.4's
   inflateInit2_ zeroes the state (zmemzero), so the fresh state is built from (fun _ => 0), not the allocator's junk g
   (the W5 twin: rt14                      s_pre).  The junk arguments stay in every signature.  Edits marked [14]. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb ModelRel
  InflateInv InflateInvRun InflateInvTab InflateInvKit InflateInvApi InflateInvLoop InflateInvCall
  Deflate DeflateInvKeep BoundArith HarnessKit HarnessSmall HarnessFacts HarnessSmallStages HarnessSmallFacts InflateLeave InflateRc InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_HarnessSmallInfl () := KReplay.lz_vm "##y;I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel4Prog3blk!ssg@HarnessSmallInfl>init_u64_rangeK!uE?1!sD@2!sD=8positive!sKI3!vs,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!v?g6ZIface8!v5'!t>>t!sB<3pow!wt~u32!wtC!vk,1!v4u3!x4-!wg31!v3=opp!yW@!xe92or00!s@9eq!|pi:InflateInv4ARRB!szg<!sz&State;iarr_u16_of!t'{32!t'j!xZ&7arr_len!yUoarr_make!tusgetC!zP8not!yQ29Datatypes6option00K!sHC2!#83=N!#4A=>pow_pos_nonneg!{'84True!sj>:pow!sf&!tv<4list01I4!sj&9micromega:ZM!s1';!t#%!w4$!|_4!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_soundK!#6B:1!va=bool!|/>!sF%1!tZA=!tZ0C!yQ<4find!w%E6!sIE7!#9]=N02!wjI5!{i@2!{KF8!txE!smG6!t~I1!sqF5!#5|78eq_ind_r!#>ht16!#A=~16!#A=$!t2x=!#9O%_u16!#<Gh!t1>32of!wb86!wb%!w`n<!#=n%_make!{J@3!yhF!sJG7!#;?75False00!um89!sC$_i!#4d-!~%61!#B's4HEAD!s|uSYNC!s|t7is_modeK!t#s=i!s3%_state01!t/t7codeptr!x/v7is_last!t#xwrap!#I6us_havedic!u+u8is_flags!v-xdmax!u%xcheck!t$xtotal!t$xwbits!t$ysize!t$yhav!t$znex!};yhold!t#x!x-x9is_length!t%xoffse!#3=xextraI!w/t!#8I&0!u't:!w1%code!#7Kwdist!t'x!u/&!z>x!u/'!#4K{!w6y7is_n!#\li!u%5di!#>_y!#6Mw!v&$!#6Lzlen!#>Zxwor!#=Xxcode!u%ysan!x+yba!#@\u6is_wa!v$yhea!#<Rt9is_wind!#p&h!t%0=!t%+_!#v#i>!t,&InvCall2UR!s|g!#UY34ist0".
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma init_u16_range : forall g b i, 0 <= init_u16 g b i < 2 ^ 16.
Proof. intros. unfold init_u16. pose proof (wrap8_range (g (b + 2 * i))). pose proof (wrap8_range (g (b + 2 * i + 1))). lia. Qed.
Lemma init_u32_range : forall g b i, 0 <= init_u32 g b i < 2 ^ 32.
Proof. intros. unfold init_u32. pose proof (init_u16_range g b (2 * i)). pose proof (init_u16_range g b (2 * i + 1)). lia. Qed.
Lemma init_u64_range : forall g b i, 0 <= init_u64 g b i < 2 ^ 64.
Proof. intros. unfold init_u64. pose proof (init_u32_range g b (2 * i)). pose proof (init_u32_range g b (2 * i + 1)). lia. Qed.

Lemma arr_get_u16of : forall g o n i, arr_get (iarr_u16_of g o n) i = init_u16 g o i.
Proof. intros. unfold iarr_u16_of. apply arr_get_init. Qed.
Lemma arr_get_u32of : forall g o n i, arr_get (iarr_u32_of g o n) i = init_u32 g o i.
Proof. intros. unfold iarr_u32_of. apply arr_get_init. Qed.

(* [comment removed for export] *)
Definition ist0 (g : Z -> Z) (b : blk) : inflate_state :=
  Eval lazy -[init_u32 init_u64 init_u16 iarr_u16_of iarr_u32_of swrap32 arr_make] in (fst (iinit_state ivar_ref g b zstrm0)).

Lemma iinit_eq : forall g b z, fst (iinit_state ivar_ref g b z) = ist0 g b.
Proof. intros. reflexivity. Qed.

Lemma UR_ist0 : forall g b, UR (ist0 g b).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessSmallInfl ()) [] "#+t#p%1p%2p%3p%4p%5p'2g0000S10Q10pB1000g000NS11g001[Q10g003?S12pB0!sD%3]S13g004;S14Q!s%-g004`S15O1O1S16O1S17O1S18O1S19O1S1:Q12O3g005ES1;g005`S1<Q12g006<Q10Q!t6'Q!sR&S1=O2S1>g007PS1?Q1=g007lS1@Q13!tF$!t>&A!s6'!t8$BO1S1CO2S1DO2S1EO2S1Fg008IS1G!t713!u4+9mS1HQ!s%&!t$,IO1S1JO1S1KO1!s9%L!tk$Q1;Q!u5':RS1M!t#1!sK%S1NO2S1OQ1?Q1NQ1@Q1AQ1:O2S1PO2S1QO2S1RQ!td:!s%-H!t_+SO1S1TO1S1U!t_'V!t_1Q!tZ3!sF%S1WO2S1X!tZ$WQ!tO%YO2S1Z!tO=HQ1T!t5%O1S1[!t7B!sF%S1\O2S1]!t7$\!t7&^O2S1_!u`@!wD+5!t>'`!tI,a!tIB!sF%S1bO2S1c!tI$b!tI&dO2S1e!uZ@`O1S1f!t:'g!t:B!sF%S1hO2S1i!t:$h!t:&jO2S1k!t::!zV$lO1S1m!t0B!sF%S1nO2S1o!t0$n!t0&pO2S1q!uD@8!vU,r!t7B!sF%S1sO2S1t!t7$s!t7&uO2S1v!wxC!~C$w!t?,x!t?B!sF%S1yO2S1z!t?$y!t?&{O2S1|!uP@!t7-}!t7B!sF%S1~O2S20!t7$~!t7%21O2S22!}+CH!s%4SO1S23!tQ'!s$/S24!t]A!sF&S25O2S26Q1?Q25!t]&7O2S28g00;fS29!si$!sl%!up/!t_+!s8+!zm$S2:!tZ5;Q2;O2S2<Q1<Q2;!so$!sc2!s+$!sb7=O2S2>O2S2?!tX+g00<A!#4k&3!tH$S2@O2S2AO1S2BQ12O2S2C!w'$2Q2AO2S2DO2S2E!uD-2!sb$IO1S2FO2S2G!u{$F!s<$8O1S2HO2S2IO2S2JQ1;Q!sc/2Bg00<^S2K!~|%2S2L!se$!s6%!tA&MO2S2N!tA44!s%:lO1S2O!uy5!w[$Q!t,$P!wi&RO2S2S!s}$F!t-1!up$T!up&1!uk$UO2S2VQ1;g00=<S2Wg00=VS2X!y$$3!#3t$2Y!yG03!|X%2ZQ2YO2!ui$Y!s<$KO1S2[O2O!t7$\!tK&!t@,!tm$]O2S2^!s?$!s+/V!s2,1R!s+$Z!s+$_!sl4!z$2!s/+J!v<5_O2S2`O2S2a!sj$!s+$1e!s+$k!s+$q!s+$v!s+$|!sJ$2!t?-!vU$!sl%bO2S2c!vG%>0S2dg00?DS2e!#8rB6O1S2f!td/g!xX:!z,$h!u81iO3S2jQ!t5EU!s^1k!t26!tT/O1S2lO3S2mg00@a!t+C!}9%!tj0!sj%nQ2_O3S2oO3S2p!vV$!yQ+5O1!s-'O3S2!w1$!{Y%28!sP-2!#3t%r!w?$0Q!zn'f0O2S2sQ1?f0g00B>S2t!#Cm$CQ!s_0uO2S2v!z3%w!se+g00DeS2xQ10Q2uf!tQ$yO2!|9$yQ13Q2OO1S2zO2O2!#E#$i201ipB1120S2{!xY%F8S2|Q2rO1S2}!y,&2TO2S2~!s[%S3!u$$2}!z]'2O2S31Q2r!sF%!sL'2Q2|Q2Xg00FQS33Q11O1g00G3S34g00GUS35O1Q34!s@$O3O1S36!vA&2v!#5#%2YO2O3S37!s|'8O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LO2S3MO2S3NO2S3OO2S3PO2S3QO2S3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO!|b'!}~0!tS$ZO2S3[!s?1!#7b$!vf$\O2S3]O2S3^O2S3_!yM,2v!xl%3`Q2rO2S3aO2S3bQ29Q2?Q3Y!s/$<Q2>g00H3S3c!#FL'3d!t7'!v/$e!#5t&:O2Q2]!vx'f!s/'g!sF'!sT$hg00H[S3ig00I7S3j!s}%f1O3!|L%i212HapB0121S3kQ3hQ3i!si'P!z%'!y|$1S3lQ!tg&!v'$mQ!t\,CO2Q2U!tS'n!s/'o!sw&!tG&C!tG,!tA'p!tA1D!tA3!}=%6Q27Q2<f4!s1&1;Q20Q21Q2<f9!s1&1;Q1zQ1{Q2<f>!s1&1;Q1tQ1uQ2<fC!s1&1;Q1oQ1pQ2<fH!s1&1;Q1iQ1jQ2<fM!s1&1;Q1cQ1dQ2<fR!s1&1;Q1]Q1^Q2<fW!s1&1;Q1XQ1YQ2<f\!s1&1;Q1OQ1QQ2<fa!s1&1;Q1>Q1EQ2<ff!s1%f]fXO1Q3nf`fYO1Q3fg00I[S3rg00J;S3s!}+$JgS3tQ!s3&KGS3uQ10!s3%eS3v!s3'LCS3wg00LgS3x!s;'MRS3yg00N1S3zQ3zg00NQS3{g00O1S3|!#4Q$O\S3}!zf$!}J$~g00P?S40Q3~O4g00PfS41O7g00QFQ!t'&Q3{O2S42g00Qhf0f2g00RZS43g00S4S44g00STS45O2Q2XQ!s6$T4f0f2O2Q45O3dg00T`!#5r$f1O3O4S46i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4Q2<f0i257__arith!s<$5i267__sat13!s7$6i27!s7&1!s7$7i283H2!zD%8i291H!s1$9f1f0O2n20010!s#$12!s/&i2:3H19!sM$:i2;2H!sd%;!sY?<3H18!sM$<i2=2H1!s2$=!sY?>3H17!sM$>i2?2H2!s2$?!sY?@3H16!sM$@i2A2H3!s2$A!sY?B3H15!sM$Bi2C2H4!s2$C!sY?D3H1!sM%Di2E2H!se%E!sY?F3H1!t[%Fi2G2H!ts%G!sY?H3H1!ui%Hi2I2H!v%%I!sY?J3H1!vw%Ji2K2H!w7%K!sY?L3H1!x,%Li2M2H!xE%M!sY?N!yW&0!yW$N!y]'O!s=&2!s7$O!z,%Q3dQ3gQ3kQ3lQ3mQ3oQ3pQ!#4z/>!#4z5>!#4z5>!#4z5>!#4z5>!#4z5>!#4z5>!#4z5>!#4z5>!#4z5>!#4z5>!#4z<Q3rQ3sO1Q!#4k%Q!#4f%Q!#4a%Q3w!#3R+yQ3z!s%${Q3|Q10Q3~Q40Q!#4D%=O2O4Q41O7Q42Q46!~|%!~p%!~g'>f!wa%5!wJ%!wg%!xF$!y#%!~:>!sF$:!s+$;!sLB<!s+$=!sLB>!s+$?!sLB@!s+$A!sLBB!s+$C!sLBD!s+$E!sLBF!s+$G!sLB!#5b$I!sLBJ!s+$K!sLBL!s+$!|h>!|]/!|R/O4Q29Q2EQ3X!s/$CQ2D!|f1cQ1AQ2@O2S47!#?q+2@O2Q2D!#?h%48!s/'9!#?q/2@!#?q34:!#?q/2A!#?q14;!~%:Cf6!~%4Cf;!~%4Cf@!~%4CfE!~%4CfJ!~%4CfO!~%4CfT!~%4CfY!~%4Cf^!~%4Cfc!~%4Cfh!~%948fcfZ!~2eg00U?!s-&bS4<!~E$!~?$1AO2S4=g00VES4>!#Yx$3S4?O2S4@!~g,12O2S4A!~jDC!~j'i2P!#7G%!~u%P!~{~!~{~!~{~!~{~!~{}i2Q!xE&4!s7$Q!xK%!~~047Q49Q4:Q!}o<D!}o6D!}o6D!}o6D!}o6D!}o6D!}o6D!}o6D!}o6D!}o6D!}o6D!}o~!}o$Q4Ag00VcS4BQ4?!}4DD!#<x/!}%~!}%~!}%~!}%~!}%~!|v/O4S4CQ29Q2JQ3W!s/$GQ2I!#FuEG!#Fu5G!#Fu5G!#Fu5G!#Fu5G!#Fu5G!#Fu5G!#Fu5G!#Fu5G!#Fu5G!#Fu5G!#Fuz4A!#Fu,FO2S4D!|~DG!#Fx~!#Fx~!#Fx~!#Fx~!#Fx~!#PLGI!|U6I!|U6I!|U6I!|U6I!|U6I!|U6I!|U6I!|U6I!|U6I!|U6I!|U|DQ4B!|U'H!#PLEI!#PL~!#PL~!#PL~!#PL~!#PL~!#PL-VQ!#:I%NQ3U!s/$LQ2M!#DXQL!#DX5L!#DX5L!#DX5L!#DX5L!#DX5L!#DX5L!#DX5L!#DX5L!#DX5L!#DX5L!#DX~!#DX$!#Nl,!$#9+4E!}7DL!#Dc~!#Dc~!#Dc~!#Dc~!#Dc~!#Dc6!}%RM!}%6M!}%6M!}%6M!}%6M!}%6M!}%6M!}%6M!}%6M!}%6M!}%6M!}%~!}%&EQ!#NVHM!#NV~!#NV~!#NV~!#NV~!#NV~!#NV:FQ29Q2SQ3T!s/$QQ2R!#E#EQ!#E#5Q!#E#5Q!#E#5Q!#E#5Q!#E#5Q!#E#5Q!#E#5Q!#E#5Q!#E#5Q!#E#5Q!#NV~!#NV'PO2S4G!|~DQ!#NV~!#NV~!#NV~!#NV~!#NV~!#NVGR!|U6R!|U6R!|U6R!|U6R!|U6R!|U6R!|U6R!|U6R!|U6R!|U6R!|U|GQ4BQ!#li$4=Q4>Q19!#lY$H!|]DR!#Na~!#Na~!#Na~!#Na~!#Na~!#Na&1FQ3S!s/$!z8$!|qD1!$%o51!$%o51!$%o51!$%o51!$%o51!$%o51!$%o51!$%o51!$%o51!$%o51!$%o>10!|t3g00WJQ10f1O2S4IQ!$7\+WhS4J!}$9!#:nCg00XLS4KQ10Q15O2S4L!}<&S4MQ34Q3zO1Q4MO8!}L;i2R4__x!$0M$RS4NQ10Q2s!$FQ%!t{$O!#|4,RS4Pf0Q1=f4O2!~'~!~'~!~'~!~'~!~'~!~'$!}oFE!}o6E!}o6E!}o6E!}o6E!}o6E!}o6E!}o6E!}o6E!}o6E!}o6E!}oPQ!}c,Q!}^XL!#;w3B!#;w$Q!}a+R!}a,R!}a=!xI$R!~I$?f0Q1DO2Q1?f1!$G[2R!}W%3!}W~!}W~!}W~!}W~!}W~!}W&!#d?%VQ3R!s/$TQ2U!#FOET!#FO5T!#FO5T!#FO5T!#FO5T!#FO5T!#FO5T!#FO5T!#FO5T!#FO5T!#FO5T!#O~~0Q!$3YET!#F<~!#F<~!#F<~!#F<~!#F<~26S4S!|MFU!|M6U!|M6U!|M6U!|M6U!|M6U!|M6U!|M6U!|M6U!|M6U!|M6U!|M~4BQ!#:j'!|M=U!#Oc~!#Oc~!#Oc~!#Oc~!#Oc~26O4S4!#c#$\Q3Q!|XF\!|X6\!|X6\!|X6\!|X6\!|X6\!|X6\!|X6\!|X6\!|X6\!|X6\!|X]g00Xo!#DpT!#c:%YO2S4Ug00YSS4V!#:P+g00Z:!s|\ZO2Q40Q4U!}w'!~LAU!#ds,[!$&t'O7!~X?\!#dt~!#dt~!#dt~!#dt~!#dt~26!~S$^Q3P!#E]&]Q!#<9G]!~_6]!~_6]!~_6]!~_6]!~_6]!~_6]!~_6]!~_6]!~_6]!~_6]!#<9~BQ!#dvE]!#<9~!#<9~!#<9~!#<9~!#<9~!#<9$W!|d'OQ!s2,N!s2'VQ3MQ!#<]%^Q3L!s>&1RQ3K!s/$!za$!#Z`DO!#Z`5O!#Z`5O!#Z`5O!#Z`5O!#Z`5O!#Z`5O!#Z`5O!#Z`5O!#Z`5O!#Z`5O!}9>4NQ!#c%$Nf8!#c%~!#c%~!#c%~!#c%~!#c%~!#c%G!$%<51!$%<51!$%<51!$%<51!$%<51!$%<51!$%<51!$%<51!$%<51!$%<51Q!#c%~!#c%:!#9o&S4X!#bn+X!#bnBS4Y!#bq+PO2S4Z!#bt%!%+l0RS4[!}M%7!#bw~!#bw~!#bw~!#bw~!#bw~!#bw&1ZQ3J!s/$!{E$!}aEX!}a6X!}a6X!}a6X!}a6X!}a6X!}a6X!}a6X!}a6X!}a6X!}a6X!#:&FWf<!#:&~!#:&~!#:&~!#:&~!#:&~!#:&GY!{G6Y!{G6Y!{G6Y!{G6Y!{G6Y!{G6Y!{G6Y!{G6Y!{G6Y!{G6Y!{G?YQ!#7|$Wf;!#7|~!#7|~!#7|~!#7|~!#7|~!#7|'_Q3I!s/$!yS$!{[E!#U;51!#U;51!#U;51!#U;51!#U;51!#U;51!#U;51!#U;51!#U;51!#U;51]!#7|F\f@!#7|~!#7|~!#7|~!#7|~!#7|~!#7|G^!{G6^!{G6^!{G6^!{G6^!{G6^!{G6^!{G6^!{G6^!{G6^!{G6^!#7|F\f?!$+s~!$+s~!$+s~!$+s~!$+s~!$+s'aQ3H!#f<&`!#f<H`!#f<5`!#f<5`!#f<5`!#f<5`!#f<5`!#f<5`!#f<5`!#f<5`!#f<5`!#f<5`!#f<~!$sw'_O2S4\!#fGC`!#fG~!#fG~!#fG~!#fG~!#fG~!#fG$]!|o'GQ!s2%1eQ3F!s/$!{+$!#9XDc!#9X5c!#9X5c!#9X5c!#9X5c!#9X5c!#9X5c!#9X5c!#9X5c!#9X5c!#9X5c!#AyFbfD!#Ay~!#Ay~!#Ay~!#Ay~!#Ay~!#AyGd!{G6d!{G6d!{G6d!{G6d!{G6d!{G6d!{G6d!{G6d!{G6d!{G6d!#AyFbfC!#Rw~!#Rw~!#Rw~!#Rw~!#Rw~!#Rw'kQ3E!s/$!y{$!{[Ei!{[6i!{[6i!{[6i!{[6i!{[6i!{[6i!{[6i!{[6i!{[6i!{[6i!#7|FhfH!#7|~!#7|~!#7|~!#7|~!#7|~!#7|Gj!{G6j!{G6j!{G6j!{G6j!{G6j!{G6j!{G6j!{G6j!{G6j!{G6j!#7|FhfG!#7|~!#7|~!#7|~!#7|~!#7|~!#7|'qQ3D!s/$!z7$!{[Eo!{[6o!{[6o!{[6o!{[6o!{[6o!{[6o!{[6o!{[6o!{[6o!{[6o!#7|FnfL!#7|~!#7|~!#7|~!#7|~!#7|~!#7|Gp!{G6p!{G6p!{G6p!{G6p!{G6p!{G6p!{G6p!{G6p!{G6p!{G6p!#7|FnfK!#7|~!#7|~!#7|~!#7|~!#7|~!#7|'vQ3C!s/$!zK$!{[Et!{[6t!{[6t!{[6t!{[6t!{[6t!{[6t!{[6t!{[6t!{[6t!{[6t!#7|FsfP!#7|~!#7|~!#7|~!#7|~!#7|~!#7|Gu!{G6u!{G6u!{G6u!{G6u!{G6u!{G6u!{G6u!{G6u!{G6u!{G6u!#7|FsfO!#7|~!#7|~!#7|~!#7|~!#7|~!#7|'|Q3B!s/$!z_$!{[Ez!{[6z!{[6z!{[6z!{[6z!{[6z!{[6z!{[6z!{[6z!{[6z!{[6z!#7|FyfT!#7|~!#7|~!#7|~!#7|~!#7|~!#7|G{!{G6{!{G6{!{G6{!{G6{!{G6{!{G6{!{G6{!{G6{!{G6{!{G6{!#7|FyfS!$,q~!$,q~!$,q~!$,q~!$,q~!$,q'2Q3A!s/$!zs$!$,nD0!$,n50!$,n50!$,n50!$,n50!$,n50!$,n50!$,n50!$,n50!$,n50!$,n50!#7|F~fX!#7|~!#7|~!#7|~!#7|~!#7|~!#7|F21!{G61!{G61!{G61!{G61!{G61!{G61!{G61!{G61!{G61!{G61!#7|F~fW!#7|~!#7|~!#7|~!#7|~!#7|~!#7|'cQ3@!$>o&b!$>oHb!{^6b!{^6b!{^6b!{^6b!{^6b!{^6b!{^6b!{^6b!{^6b!{^6b!$>o~0Q!$>dEb!&3`~!&3`~!&3`~!&3`~!&3`~!&3`'pQ3?Q29Q!&~@$!&~6%Q2iO2O2S4!zh%!&\6$xQ10Q2jf1O3S4_!&}i$4_!&{i&HO2S4`!&}l+!&}g$!se$!t$1l!t$%a!t$4m!t$%b!t$&bQ!su5S4c!su3_!su%d!su4o!su%e!su&eQ1P!su5fO2!{j$^g00Z^S4g!&Zt$[<S4hQ!'&{-2gf1O3!tK2!to%i2S1z!wL$SS4ig00\PS4j!sd74_g00^4S4k!sD2Q2if1O4O6i2T2Hi!ss$T!s+$0Q29Q4cQ4f!tv$aQ!tq$Q!tl3k!t-%iQ!tG3!s?&bQ!tB3kQ2l!tB%!t<010Q4d!t3&!'9V2n!uy14ZO!&oG$S!';,2!sP&4eg00_W!sA2Q2_!tF5O4O4Q2pe!zQ$qQ3>!#8$Eq!#8$5q!#8$5q!#8$5q!#8$5q!#8$5q!#8$5q!#8$5q!#8$5q!#8$5q!#8$5q!#8$z!&bI%3!&:['lQ4VQ4l!#88Cq!%@x~!%@x~!%@x~!%@x~!%@x~!%@x%NQ3=Q!&0c%8Q3<!s/$!|L$!|xE6!|x66!|x66!|x66!|x66!|x66!|x66!|x66!|x66!|x66!|x66!#R{E25f\!#R{~!#R{~!#R{~!#R{~!#R{~!#R{G7!{G67!{G67!{G67!{G67!{G67!{G67!{G67!{G67!{G67!{G67!#R{E25f[!#R{~!#R{~!#R{~!#R{~!#R{~!#R{'rQ3;!{RFr!{R6r!{R6r!{R6r!{R6r!{R6r!{R6r!{R6r!{R6r!{R6r!{R6r!#Ro~!%]-,S4m!#A`<r!%p[~!%p[~!%p[~!%p[~!%p[~26S4n!|Y${Q3:Q10Q2wg00a!s1%v!#Lh%!&2p$2!&$C$2f0!#Pc$012Sf0!'Qv$aV!#La$!'LX$4oO6Q1;Q4O!%D~%2O2O2!}_?!t0%6!t0%6!sW$!s=+!#R<&uf7O3S4p!#R<%pQ!'Rp$f4!sd&8!sd%9!sd+!~Q+!sm2;O3S4q!sm&q!sm';!#3%2!s_5?O3S4r!s_&r!s_'@!#3N2!s_5CO3S4s!s_&s!s_'E!#yB3!s_4GO3S4t!s_&t!s_'J!#yg3!s_4KO3S4u!s_&u!s_'O!#z43!s_4OO3S4v!s_&v!s_'T!#zY3!s_4SO3S4w!s_&w!s_'Y!#z~3!s_4WO3S4x!s_&x!s_'^!#{K3!s_4[O3S4!'Xw%4y!s_'c!#{p3!s_4_O3S4z!s_&z!s_'h!#|=3!s_4cO3S4{!s_&{!s_'m!#7;%sffO1Q10fb!#7;$nfe!&[k%p-0Q!&>W7bnS4!#Qo$!#7U$f1Q!s6%!s<4IO4f!#7|'O4O4!%PF`K!uH$3O2S4}Q4B!&%|,!%PN'!&@$ZQ4}!sr2g00cLS4~!s`7f3O6O8!%QaBi2U4__p!&@:$U!vm&!%Qo$2O2Q4Of3!#]|'!s+%12R!s+$Uf0!x76jO3S50!x7%50!x7'jf`faO4!#:}4i2V1g!s1$Vi2W3H2!#5U$W!s+$!#;7=i2X3H2!u+%X!s+$!#;>B!#<2$=!#<2G?!#<2GA!#<2GC!#<2GE!#<2GG!#<2GI!#<2GK!#<2GM!#<2GL!#;dT!s+$!#`?$!#b{,30Q39Q2}!#EQE~f5!#EQ3~f:!#EQ3~f?!#EQ3~fD!#EQ3~fI!#EQ3~fN!#EQ3~fS!#EQ3~fX!#EQ3~f]!#EQ3~fb!#EQ3~fg!#EQ:p-0!#ETC!#3S8g00d0!#3U74mO6!#48+!#3?82O6S51!#3@AUp-0Q2rg00dT!~z%f1!#3&,Uf0Q2~fc!#P+/Q!xp'!}l+9!}lH;!}lH=!}lH?!}lHA!}lHC!}lHE!}lHG!}lHI!}lHK!}lH!#FRB!}f5Q!#k?&9Q32Q38!}`$!$5$Fr!&tf5r!&tf5r!&tf5r!&tf5r!&tf5r!&tf5r!&tf5r!&tf5r!&tf5r!&tf5r!&tf:!}c_!%{HG!#?+3!}WI31!}L5r!}L2!&uJ'!#<gF!sF$!#<`~!#<`~!#<`~!#<`~!#<`'!}F5!x-%!sj&000Q36g00e1Q37f0Q43Q!'y^%!yN$5O1O2O1!#Pr%LO4!s$e!~j$_Q3a!s/$[Q3^!$/z%3Z!$/zG3Z!#\143Z!#\143Z!#\143Z!#\143Z!#\143Z!#\143Z!#\143Z!#\143Z!#\143Z!#\143Z!#\1~!%Gk&1C!'<dD3Z!$0&~!$0&~!$0&~!$0&~!$0&~!$0&'TQ3!&8c4c!+%]&Q3e!sI%!'ep%5!$,r%!'~i02!'ev2!'es/3\!$-P/1!}g:]!#=b43]!#=b43]!#=b43]!#=b43]!#=b43]!#=b43]!#=b43]!#=b43]!#=b43]!#=b43]!#=b:52!'3J'f1f\O1Q3]!&9|g!&c6%g00ePO3!}~D!&:16!'3f~!'3f~!'3f~!'3f~!'3f~!'3f'!#<4%`Q2r!$5D&2Q10!+4T$!#Z$$!'~/$SQ4!$5J$2O2Q2vQ4oO6Q4n!#<x%1!+5v&1<g00enS53Q2;O!+B<$;g00gDS54!#gW$YO2Q3bO2e!tR$M!s+$K!s+$I!s+$G!s+$E!s+$C!s+$A!s+$?!s+$=!s+$;!s+$9!tF/Q53g00hZg00j3S55Q2;Q12Q2F!s+$!+F;&PQ1=!uY$2Q2Y!s/&12Q2u!#@3&!s:'NQ1WQ1\g00kTS56Q12O1Q!s-'1bQ1hQ1nQ1sQ1yQ1~!sj$jQ2mQ2o!+>{'!tC+5f0Q2FQ2YOVS57O1S58!v9%58Q!v4&1!+HM/loQ!sN%9!#]d%9Q2A!sN112g00nH!sN&:!sN&:!'R{$!sv3oa!sN&;!sN&;!sv42Bg011>!sN&<!sN&<!tF812X!sN&=!sN&=!$?<%!sN241!sN&>!sN&>Q1D!sN65K!sN&?!sN&?!sN-2W!zL%g016eS5@!sQ&AQ!+IK,2ZQ5A!vr&AQ!+I;&!t428?S5B!sd&C!t7&C!u/99YS5D!sQ&E!sQ&E!sQ9;3S5F!sQ&G!sQ&G!sQ9<M!sN&HO2S5I!sQ$H!v09=f!sQ&JO2S5K!sQ$J!s|9??!sQ&L!tL&L!sN9@Z!sN&M!sN&M!sN9B5!sN&N!sN&N!sN,g01COS5Op-0g01Dj!sP$Q4dQ3iQ3ii2Y1xi2Z3ofsn0112Y00031012Z0000Q1;Q!sa'FF!sa1!sU:!te-Gc!te&P!te&P!u59I!v,'Q!sN&Q!sN9J\!sN&R!sN&R!sN9L6!sN&S!sN&S!sN9MO!sN&T!sN&T!sN9Ni!sN&U!sN&U!sN9P!zi'VO!{>%V!$I[%Q1;Q2dg01Q[!sH$g01S4!s0'T!yy%!|#%!|E'Ug!w3%!+L<'!t9,!~U$W!|b'W!ta&W!~U9XY!sN&X!sN&X!u1-!t;'Z!~R%!}T,!$Kn0!+Lr$1[JS5YQ!#7LjQ!#7Gc1!#7G+ZO1O2S5[!uw+<Q!#m|'!u&~!u&U2!u&,\O1f1O3S5]!w`&]Q!+P%-!$Q;+2|!+KG%5C!#}m$5^O1S5!+WM$<Q5FQ5ZO1Q5B!s-$S5`!z;&D!s6&aQ5!$QD,Q1;Q5_!t?$!s?%!t''FQ5\O1!s]$\O1O!#q~/!tR&!+PS'1\e!ym&b!+PN-!sq'[!$S`%5@Q!wa'cO3S5d!st%O2!s$e!{M';Q!#6h+C!s?'!#7N+!tU%J!s\+!u8$p-0Q5b!sO$d!#:I'Q5`!{f%!s4+5cO3O!|8/!{p%!yg$7O1O!$&C$Q5^O2i2[1bn1!#5g&21112[01O2O2eg01^Dg01_Z!#D#$O1epB012[!s+$Vo").
Qed.

(*         (E9z-model, (B') r6/r8): the initial state has wbits 15, so WCL (a premise of every inflate call's entry) holds *)
Lemma WCL_iinit : forall g b z, WCL (fst (iinit_state ivar_ref g b z)).
Proof. intros g b z Hb. rewrite iinit_eq in Hb. unfold ist0 in Hb. cbn [is_wbits] in Hb. discriminate Hb. Qed.

Lemma UR_iinit : forall g b z, UR (fst (iinit_state ivar_ref g b z)).
Proof. intros. rewrite iinit_eq. apply UR_ist0. Qed.

Theorem UI_iinit : forall g b z, UI (fst (iinit_state ivar_ref g b z)).
Proof.
  intros g b z. split; [apply UR_iinit|].
  unfold iinit_state.
  (*                          zlib 1.4 inflateReset2 also sets reqwrap / reqbits *)
  destruct (inflateReset ivar_ref
              (iset_reqbits (iset_wbits (iset_reqwrap (iset_wrap (iinit_pre ivar_ref g b) 5) 5) 15) 15) z)
    as [[s' z'] rc] eqn:E.
  assert (RC : rc = Z_OK).
  { apply (f_equal snd) in E. cbn [snd] in E. rewrite <- E. reflexivity. }
  cbn [fst].
  pose proof (is_of_oracle_lens (iv_lay ivar_ref) (fun _ : Z => 0) b)   (* [14] zmemzero *) as (L1 & L2 & L3).
  exact (reset_ok ivar_ref _ z s' z' rc E RC ltac:(exact L1) ltac:(exact L2) ltac:(exact L3)).
Qed.

Corollary UI_is0 : forall kI, UI (is0 kI).
Proof. intros kI. unfold is0. apply UI_iinit. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section LOOP.
  Variable compr : arr.          (* [comment removed for export] *)
  Variable n : Z.                (* [comment removed for export] *)
  Hypothesis Hn : 1 <= n <= 2 ^ 20.
  Hypothesis Hlen : arr_len compr = cb n.
  Hypothesis Hcb : u8a compr.

(* [comment removed for export] *)

  (* [comment removed for export] *)
  Record II (s : inflate_state) (c : czs) (unc : arr) : Prop := MkII {
    ii_ui : UI s;
    ii_zs : zret_ok (mkZRet 0 [] (cz_z c) Z_OK);
    ii_in : cz_next_in c = zs_total_in (cz_z c);
    ii_out : cz_next_out c = zs_total_out (cz_z c);
    ii_inle : 0 <= cz_next_in c <= cb n;
    ii_outle : 0 <= cz_next_out c <= n;
    ii_len : arr_len unc = n }.

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
  (* [comment removed for export] *)
(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)
End LOOP.

Corollary WCL_is0 : forall kI, WCL (is0 kI).
Proof. intros kI. unfold is0. apply WCL_iinit. Qed.
