(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/Spec/PrintfFormats.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 102 lines of code are new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith List Lia Bool String Ascii.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.Spec Require Import PrintfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PrintfFormats () := KReplay.lz_vm "##>=I47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?2!sD=8positive03!sKG1!sKG2C!u:78eq_ind_r!uX29Datatypes4list!ux4!sF-bool!u}>3eqb!u~@!u4-!tI81C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only5GzFPA4Spec;PrintfModel:digits_aux!t\<3nat!w{/!sE71!u}=add!sC=div!u|B2!sc<6modulo!za82eq!wa>8eqb_spec!xK<7reflec!xn$!sk&9micromega:ZM!s1';!t$%!wc$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!{<=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr02!stD3Op2!spG!},>!ur$!sF=6option!tZ8!ut35!t~I3!sqF3!x:<8B!sJ&C!zc@CZ!sT$Checker_soundK!|D;!v=>bool01!t:A=!t:0C!{Y<4find!#7@73not!}p<9mod_small!v~I5!#:D=!t4>div!t4%!#7%y=!#7%$Formats<!#7'+_S!#8C~!#8C'ec_!tB%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope list_scope.





Definition FMT_emit : list Z := [37; 100; 10; 0].
Definition FMT_usage : list Z := str "usage: %s INPUT" ++ [10; 0].
Definition FMT_too_big : list Z := str "cli: input >= %u bytes, refused" ++ [10; 0].
Definition FMT_cannot_open : list Z := str "cli: cannot open %s" ++ [10; 0].
Definition FMT_read_error : list Z := str "cli: read error on %s" ++ [10; 0].
Definition FMT_precond : list Z := str "p11-kit: '%s' not true at %s" ++ [10; 0].
Definition FMT_unreached : list Z := str "p11-kit: shouldn't be reached at %s" ++ [10; 0].
Definition FMT_msg : list Z := str "%s:%zu: %s" ++ [0].



Definition pieces_emit (i : Z) : list (list Z) :=
  if i =? 0 then [[]; []; [48]; []; [10]]
  else if i <? 0 then [[]; [45]; dec_digits (- i); [10]]
  else [[]; []; dec_digits i; [10]].
Definition pieces_msg (file : list Z) (line : Z) (msg : list Z) : list (list Z) :=
  [ []; []; file; [58]; []; [] ] ++ (if line =? 0 then [[48]; []] else [dec_digits line]) ++ [ str ": "; []; []; msg ].


Example pieces_emit_ex0 : printf_pieces FMT_emit [PA_i 0] = Some (pieces_emit 0, 2).
Proof. vm_compute. reflexivity. Qed.
Example pieces_emit_ex1 : printf_pieces FMT_emit [PA_i (-2147483648)] = Some (pieces_emit (-2147483648), 12).
Proof. vm_compute. reflexivity. Qed.
Example pieces_emit_ex2 : printf_pieces FMT_emit [PA_i 7] = Some (pieces_emit 7, 2).
Proof. vm_compute. reflexivity. Qed.
Example pieces_usage_ex : printf_pieces FMT_usage [PA_s (str "prog")] = Some ([ str "usage: "; []; []; str "prog"; str " INPUT" ++ [10] ], 18).
Proof. vm_compute. reflexivity. Qed.
Example pieces_cannot_open_ex : printf_pieces FMT_cannot_open [PA_s (str "f")] = Some ([ str "cli: cannot open "; []; []; str "f"; [10] ], 19).
Proof. vm_compute. reflexivity. Qed.
Example pieces_read_error_ex : printf_pieces FMT_read_error [PA_s (str "f")] = Some ([ str "cli: read error on "; []; []; str "f"; [10] ], 21).
Proof. vm_compute. reflexivity. Qed.
Example pieces_too_big_ex : printf_pieces FMT_too_big [PA_u 67108864] = Some ([ str "cli: input >= "; []; []; str "67108864"; str " bytes, refused" ++ [10] ], 38).
Proof. vm_compute. reflexivity. Qed.
Example pieces_precond_ex : printf_pieces FMT_precond [PA_s (str "lexer != NULL"); PA_s (str "p11_lexer_next")]
                            = Some ([ str "p11-kit: '"; []; []; str "lexer != NULL"; str "' not true at "; []; []; str "p11_lexer_next"; [10] ], 52).
Proof. vm_compute. reflexivity. Qed.
Example pieces_unreached_ex : printf_pieces FMT_unreached [PA_s (str "p11_lexer_next")]
                              = Some ([ str "p11-kit: shouldn't be reached at "; []; []; str "p11_lexer_next"; [10] ], 48).
Proof. vm_compute. reflexivity. Qed.
Example pieces_msg_ex1 : printf_pieces FMT_msg [PA_s (str "fuzz-input"); PA_z 12; PA_s (str "invalid field line: no colon")]
                         = Some (pieces_msg (str "fuzz-input") 12 (str "invalid field line: no colon"), 43).
Proof. vm_compute. reflexivity. Qed.
Example pieces_msg_ex2 : printf_pieces FMT_msg [PA_sn; PA_z 0; PA_s (str "x")]
                         = Some ([[]; []; str "(null)"; [58]; []; []; [48]; []; str ": "; []; []; str "x"], 11).
Proof. vm_compute. reflexivity. Qed.
Example pieces_msg_ex3 : printf_pieces FMT_msg [PA_sn; PA_z (2^64-1); PA_s []]
                         = Some ([[]; []; str "(null)"; [58]; []; []; str "18446744073709551615"; str ": "; []; []; []], 29).
Proof. vm_compute. reflexivity. Qed.
Example pass1_ok_ex : map pass1_ok [FMT_emit; FMT_usage; FMT_too_big; FMT_cannot_open; FMT_read_error; FMT_precond; FMT_unreached; FMT_msg]
                      = repeat true 8.
Proof. vm_compute. reflexivity. Qed.

Example unmodelled_ex : (printf_pieces (str "%zd" ++ [0]) [PA_z 1], printf_pieces (str "%g" ++ [0]) [PA_g 0], parse_dir (str "zx" ++ [0])) = (None, None, None).
Proof. vm_compute. reflexivity. Qed.




Lemma digits_aux_S : forall f b d y acc,
  digits_aux (S f) b d y acc = if y =? 0 then acc else digits_aux f b d (y / b) (d (y mod b) :: acc).
Proof. reflexivity. Qed.
Lemma digits_aux_acc : forall f b d y acc, digits_aux f b d y acc = digits_aux f b d y [] ++ acc.
Proof.
  induction f as [|f IH]; intros b d y acc; [reflexivity|]. rewrite !digits_aux_S.
  destruct (y =? 0)%Z; [reflexivity|]. rewrite (IH _ _ _ (d (y mod b)%Z :: acc)), (IH _ _ _ [d (y mod b)%Z]). rewrite <- app_assoc. reflexivity.
Qed.
Lemma digits_aux_fuel : forall b f d y acc, (1 < b)%Z -> (0 <= y < b ^ Z.of_nat f)%Z ->
  digits_aux f b d y acc = digits_aux (S f) b d y acc.
Proof.
  intros b. induction f as [|f IH]; intros d y acc Hb Hy.
  - rewrite digits_aux_S. rewrite Z.pow_0_r in Hy. replace y with 0%Z by lia. reflexivity.
  - rewrite !digits_aux_S. destruct (Z.eqb_spec y 0); [reflexivity|].
    apply IH; [lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hy by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm. lia.
Qed.
Lemma dec_digits_0 : dec_digits 0 = [].
Proof. reflexivity. Qed.
Lemma dec_digits_small : forall x, (1 <= x <= 9)%Z -> dec_digits x = [48 + x]%Z.
Proof.
  ltac2:(KReplay.run1z (kr_t_PrintfFormats ()) [] "#%9>p%1p%2p%3p%4p'2g0000S10g000NS11g000iS12g001ES13g001cS14O1f0O2Q12f0Q!s<$2HS15g002mS16Q16Q14O1!s$%S17O2O2S18g003RS19g0040S1:Q10O1g004PS1;Q!s6,50S1<f!s0$MS1=O2S1>g005kS1?!sJ'6KS1@g0089S1AQ!s%Xg008XS1B!ts%CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TQ13!v+$5!v23UQ!w+$97S1V!sK'!s%+5!sQ-!sU%Wf0O2S1Xi201vpB0120S1Yg009TS1Zf1Q1UO2S1[g00:1S1\Q10Q1VQ1Wg00:QS1]!sI&O2Q!vb&O3S1^O5S1_n010!s#$20001!wN-;1S1`!s6'f0Q!s}-f!sp2aO3i211l!ti$1Q19!s]'Q!xH,Q1<Q1[Q1=O2Q1^Q1@Q1SQ1UQ1YQ1Z!s@$!u:$b!t6/Q1]!s@'!s\$O3S1cO5S1d!u+9Q!u#,!tH1f2!tG$S1e!u,'f0!si00Q1aO3!u6Db!u6&c!u6$R!u6-b!u6&f!u64b!u6+cO3S1gO5S1h!tK-1!u6E!u++!t^3Zf2!tF&i!uW&j!tN2!sG&!wv1k!ut3!v&Wf!v&&g!v&$Q!v&-f!tb&l!v&4f!t[+gO3S1mO5S1n!v&gjQ1k!v;4Q1i!tX&o!v<&p!t`4i!t`+kO3S1q!v801!v821!z53!vFGl!vF&m!vF$P!vF-l!tl&r!td4l!td+mO3S1sO5S1t!vFxpQ1q!vW6o!ti&u!vW&v!tq4o!tq+qO3S1w!vW>1!vW3!veWr!ve&s!ve$O!ve-r!tz&x!tr4r!tr+sO3S1yO5S1z!ve~!ve-vQ1w!vv6u!tz&{!vv&|!u&4u!u&+wO3S1}!vvL!w+hx!w+&y!w+$N!w+-x!u0&~!u$4x!u$+yO3S20O5S21!w+~!w+?|Q1}!w=6{!u3%2!#8U%23!u;4{!u;+}O3S24!w=Z!wKh~!wK%20!wK$M!wK-~!u>&5!u64~!u6'20O3S26O5S27!wK~!wKO23Q24!w\52!#:Z%28!w\&9!uL32!#:['24O3S2:!w\h!wjg25!wj&6!wj$L!wj,25!uL&;!uD45!uD+6O3S2<O5S2=!wj~!wj`29Q2:!w{68!uU&>!w{&?!u]48!u]+:O3S2@!w{v!x1h;!x1&<!x1$K!x1-;!uZ&A!uR4;!uR+<O3S2BO5S2C!x1~!x1q2?Q2@!xB6>!uf&D!xB&E!un4>!un+@O3S2F!xB~!xB%!xPhA!xP&B!xP$J!xP-A!uh&G!u`4A!u`+BO3S2HO5S2I!xP~!xP~!s7$EQ2F!xa6D!uw&J!xa&K!v#4D!v#+FO3S2L!xa~!xa7!xohG!xo&H!xo$I!xo-G!uv&M!un4G!un+HO3S2NO5S2O!xo~!xo~!xo82KQ2L!y$6J!v0&P!y$&Q!v84J!v8+LO3S2R!y$~!y$E!y6hM!y6&N!y6$H!y6-M!v+&S!u|4M!u|+NO3S2TO5S2U!y6~!y6~!y6I2QQ2R!yG6P!vA&V!yG&W!vI4P!vI+RO3S2X!yG~!yGS!yUhS!yU&T!yU$G!yU-S!v:&Y!v24S!v2+TO3S2ZO5S2[!yU~!yU~!yUZ2WQ2X!yf6V!vR&\!yf&]!vZ4V!vZ+XO3S2^!yf~!yfa!ythY!yt&Z!yt$F!yt-Y!vH&_!v@4Y!v@+ZO3S2`O5S2a!yt~!yt~!ytk2]Q2^!z,6\!vc&!#fR$S2c!vk4\!vk+^O3S2d!z,~!z,o!z;h_!z;&`!z;$E!z;-_!vV&e!vN4_!vN+`O3S2fO5S2g!z;~!z;~!z;|2cQ2d!zL6!#mV%2h!zL&i!v|4!#m^'2dO3S2j!zL~!zL}!zZhe!zZ&f!zZ$D!zZ-e!vd&k!v\4e!v\+fO3S2lO5S2m!zZ~!zZ~!zZ~!zZ22iQ2j!wD21ZQ2h!w,&n!zk&o!w54h!w5+jO3S2p!zk~!zk~!zk0!zyhk!zy&l!zy$C!zy-k!vr&q!vj4k!vj+lO3S2rO5S2s!tg1!t2,!zy~!zy~!zy~!zy'2oQ2p!uB0!{2%n!w>&t!{2&u!wF4n!wF+pO3S2v!{2~!{2~!{2>!{@hq!{@&r!{@$AQ1BO1!{E-q!w,&w!v}4q!v}+rO3S2xO5S2y!tl1!t7,!{E~!{E~!{E~!{E<2uQ2v!uS0!{V%t!wO&z!{V&{!wW4t!wW+vO3S2|!{V~!{V~!{VL!{dhw!{d&x!{d$B!{_-w!vl$!w'4w!w'+xO3O5!t^1!t%,!{V~!{V~!{V~!{VM2{Q2|!ud0!{g%z!wW&=!w\6z!w\+|O3!{^~!{^~!{^Z!{lMg00;Kf1!v_$g00;mS2}!zg$0!s;%3Q1>O2!zc$;Q!sA+3!sA&!{77f1!{68<Q1Zf!#|<&~!ww7!sD'30O!$:>-3!sn5Q2!$%q%3!xh:!$%v'3!sh$3!sh53!$$=%34!sh83!$$:'33O3S35!sh64!sh&6!sh94!sh+5O3S37!sh66!sh&8!sh96!sh+7O3S39!sh6!#}V%3:!sh9!#}S'39O3S3;!sh6:!sh&<!sh9:!sh+;O3S3=!sh6<!sh&>!sh9<!sh+=O3S3?!sh6!#zP%3@!sh9!#zM'3?O3S3A!sh6@!sh&B!sh9@!sh+AO3S3C!sh6B!sh&D!sh9B!sh+CO3S3E!sh6!#w'%3F!sh9!#w$'3EO3S3G!sh6F!sh&H!sh9F!sh+GO3S3I!sh6H!sh&J!sh9H!sh+IO3S3K!sh6!#s?%3L!sh9!#s<'3KO3S3M!sh6L!sh&N!sh9L!sh+MO3S3O!sh6N!sh&P!sh9N!sh+OO3S3Q!sh6!#o4%3R!sh9!#o1'3QO3S3S!sh6R!sh&T!sh9R!sh+SO3S3U!#>h23T!sG$!s^4T!s^+U!#>h4!s4~!s4~!s4f!#:@5!vV,f5O!#8^/VO3f!#B'$0f4Q1=O3S3Wp-0p-0!sZ$?g00<PS3XO1Q1:Q3XO1g00=<Q10f1O2S3Yg00=ZS3Z!sy$g00>8S3[g00>\S3\!s;'?GS3]g00?fS3^Q3^g00@FS3_g00@fS3`Q!sQ&Q3]Q!sG$Q!sB$AJS3a!$U#$B5!t^$4O2S3bg00BXg00C?S3c!s>$=O2S3dO4g00CbS3eO7g00DBS3fQ3^O1Q3[!t1:DdS3g!sB7Q!td9Q!t_$Q!tE&3!$VO$2g00EHS3hQ3bO4Q3eO7S3ig00EoS3j!sm7f3O6O7Q!tm+!sK94O6O8O8g00FS!sG,_O2S3kg00G5f0f2g00GgS3lQ1;g00HAS3mO2!xA$!s6$af0f!|2$mO3dg00IM!vO%f1O3O4S3ni224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__p!s4%6i274__p2!s4$7!y]-!yv$!wm$3Q11Q12!vY'f1O2f2O2f4pB1000!s++125!s+$6!s+$7f0!#AW/!#AJ&!{?-6!{?1oO3Q12f6Q17O2f6f1f5O5i287__arith!uC$8i291e!t|$9f!zh%IlQ3WO!#L?$0Q1=!u5'!tH'!#52-!uH%!#4F2f!#?Q'!t]-!#YV4f0!#5k%q!sk80!#52'pO3S3r!#6T5!#V7%3s!#6T8!#V<'3rO3S3t!sh6s!sh&u!sh9s!sh+tO3S3!#S:53!$N4%3w!sh9!$N1'3vO3S3x!sh6!#OU$S3y!sh9!#Ot'3xO3S3z!sh6y!sh&{!sh9y!sh+zO3S3!#Lg53!$L3%3}!sh9!$L0'3|O3S3~!sh6}!sh%4!y$8!sE'O2Q3~O3S4!#HT54!x}&4!#HT84!x~+41O3S4!#HT54!#HT%4!#HT84!#HT'43O3S4!#HT54!#HT%4!#HT84!#HT'45O3S4!#HT54!#HT%4!#HT84!|%+47O3S4!#HT54!#HT%4!#HT84!#HT'49O3S4!#HT54!#HT%4!#HT84!#HT'4;O3S4!#HT54!#HT%4!#HT84!#HT'4=O3S4!#HT54!#HT%4!#HT84!#HT'4?O3S4!#HT54!#HT%4!#HT84!#HT'4AO3S4!#HT54!#HT%4!#HT84!#HT'4CO3S4E!#BT24!#H3$!s^4!#HJ'4E!#BT~!#BT~!#BTg!#BF43oO3i2:1zpB012:!#9:$f!#@G$!#99,!vn%X!#8m+!s_$!sZ&3l!sO+3VO2Q30g00JEf5!w_$0Q1?Q!#Bk-Q3YQ!#BZ%!#@r9Q!#@m:i!#@pAbQ3h!#@v&7O2!#@f%!#@C-!#AnVdQ!#A\-!tQCg00J!tS+U!tS-O8Q3kQ3n!#@C$!#@7$!#@-$!#?~$!sW$8!#?R&=f!#C&$KO!$qe'!#?O-f0f6f5O!sm%8S4FO3O6!#>4;Q1=!|_%!#YC61=!}'&G!}'8!sE&O!#YC%4H!}m6!$Gf%4I!}m9!$Gk'4HO3S4J!sh6I!sh&K!sh9I!sh+JO3S4!$F054K!sh&M!sh9K!sh+LO3S4N!sh6!$Cl%4O!sh9!$Cq'4NO3S4P!sh6O!sh&Q!sh9O!sh+PO3S4!$A}54Q!sh&S!sh9Q!sh+RO3S4T!sh6!$?S%4U!sh9!$?X'4TO3S4V!sh6U!sh&W!sh9U!sh+VO3S4!$=S54W!sh&Y!sh9W!sh+XO3S4Z!sh6!$:s%4[!sh9!$:x'4ZO3S4\!sh6!$y:%4]!sh9!$y?'4\O3S4!$8b54]!sh&_!sh9]!sh+^O3S4`!sh6!$5t%4a!sh9!$5y'4`O3S4b!sh6a!sh&c!sh9a!sh+bO3S4!$3R54c!sh&e!sh9c!sh+dO3S4f!sh6!$0V%4g!sh9!$0['4fO3S4h!sh6g!sh&i!sh9g!sh+hO3S4j!#=m3!$w>$!s^4!$wU'4j!#=m~!#=m~!#=mzVO3eQ2~g00Kk!#<w$!#8q$i2;1npB012;f0O1i2<1bi2=1rn10212<12=0102111291112;pB212<!s+$=Q2yg00LNS4k!wf,2wQ2xO5O6Q2sQ4k!#~l12qQ2r!sD%m!sD$!$/L&2kQ2l!s?%g!s?$!$7`&2eQ2f!s?%a!s?$!$?U&2_Q2`!s?%[!s?$!$G'&2YQ2Z!s?%U!s?$!$N:&2SQ2T!s?%O!s?$!$U&&2MQ2N!s?%I!s?$!$[S&2GQ2H!s?%C!s?$!$a]&2AQ2B!s?%=!s?$!$gH&2;Q2<!s?%7!s?$!$ll&25Q26!s?%1!s?$!$qq'~Q20!s?$1z!s?$!$vW'xQ1y!s?%t!s?$!$zv'rQ1s!s?%n!s?$!$~v'lQ1m!s?%h!s?$!%&W'fQ1g!s?%d!s?$!%,t'bQ1c!s?%_!s?$!%0E'[Q1^!s?%!$'x$T!x2'!#r/+O5!sY$T!s>5!#?b/g00N@f1O!#X;01O!#V\,O3ei2>2Hx!zI$>i2?1!s1%?o").
Qed.
Lemma dec_digits_step : forall x, (10 <= x < 2^64)%Z -> dec_digits x = dec_digits (x / 10) ++ [48 + x mod 10]%Z.
Proof.
  intros x Hx. unfold dec_digits at 1. change 20%nat with (S 19). rewrite digits_aux_S.
  destruct (Z.eqb_spec x 0); [lia|]. rewrite digits_aux_acc. apply (f_equal2 (@app Z)); [|reflexivity]. unfold dec_digits. apply digits_aux_fuel; [lia|].
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
  apply Z.lt_trans with (2^64)%Z; [lia|]. vm_compute. reflexivity.
Qed.
Lemma digits_aux_length : forall f b d y acc, (Datatypes.length (digits_aux f b d y acc) <= f + Datatypes.length acc)%nat.
Proof.
  induction f as [|f IH]; intros b d y acc; [cbn; lia|]. rewrite digits_aux_S.
  destruct (y =? 0)%Z; [cbn; lia|]. specialize (IH b d (y / b)%Z (d (y mod b)%Z :: acc)). cbn [Datatypes.length] in IH. lia.
Qed.
Lemma dec_digits_length : forall x, (Datatypes.length (dec_digits x) <= 20)%nat.
Proof. intros x. unfold dec_digits. pose proof (digits_aux_length 20 10 (fun v => 48 + v)%Z x []) as L. cbn [Datatypes.length Nat.add] in L. exact L. Qed.
Lemma dec_digits_nz : forall x, (1 <= x < 2^64)%Z -> dec_digits x <> [].
Proof.
  intros x Hx. destruct (Z_lt_le_dec x 10).
  - rewrite dec_digits_small by lia. discriminate.
  - rewrite dec_digits_step by lia. intros E. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
Qed.
Lemma dec_digits_zlength : forall x, 0 <= zlength (dec_digits x) <= 20.
Proof. intros x. unfold zlength. pose proof (dec_digits_length x). lia. Qed.
