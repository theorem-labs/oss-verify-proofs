(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/P/F_fmt_fp_calls.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 3 of its 313 lines of code are new or changed and 5 lines of the source are left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Lib Require Import SFModelF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.SF Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzFP.P Require Import F_letf2 F_fixunstfsi F_floatsitf F_floatunsitf F_extenddftf2
     F_fe_getround F_addtf3_A F_addtf3_E F_subtf3 F_multf3_tail F_multf3 F_divtf3 F_frexpl F_signbitl F_fpclassifyl
     F_memset F_memcpy F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_F_fmt_fp_calls () := KReplay.lz_vm "##MzI47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rC:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzFP4Spec9SoftFloat4lo64I!tQ72eq00!s@29Datatypes4bool!u34!sF-negb!sD<3orbC56Stdlib6ZArith6BinInt1Z3ltb!um~!um$5add64!tQ<6shift!wC~!wC%5shl64!xQ~!xQ%hi64C;!t3m7PlainE0!t;$1P>F_fmt_fp_calls5canonK!{Z?2!sD=8positive03!sKG1!sKG2!z%>e!z%~!z%%8mul_core!tT<4lxor!sD>and!ts~!ts$6MASK48!w|@1!ve=eq!ve~!ve%6ABS_HI!t5~!t5%INF!t5~!t5'5mk128!zV>o!#4'~!zV%QUIET!ub~!ub'7QNAN_HI!#9B<prod00!tV~!tV$=norm_denormalK!t\A!{S>su!#:Z=addK!#<<:1!#7'~!#7'0:hi64_canon!tC~!tC3lo!tC+!z{~!z{$f128_mul!#<'~loat4EXPK!~l~!~l%EXPK2!vR~!vR%div!#:#$!wc~!wc,div!#7S~loat6SPEC_!we~!we%6SIGN!#C-~!#C-$5sub!t4~!t4&3b2z!xo~!xo%add_mai!~e~!~e/add".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Ltac norm_rsegs := idtac.




Local Open Scope Z_scope.

Lemma lo64_range : forall x, 0 <= lo64 x < 2^64.
Proof. intros. unfold lo64, wrap64, ONES64. rewrite land_W64. apply Z.mod_pos_bound. lia. Qed.
Lemma hi64_range : forall x, 0 <= hi64 x < 2^64.
Proof. intros. unfold hi64, wrap64, ONES64. rewrite land_W64. apply Z.mod_pos_bound. lia. Qed.


Definition canon (x : Z) : Z := lo64 x + 2^64 * hi64 x.

Lemma lo64_canon : forall x, lo64 (canon x) = lo64 x.
Proof. intros. unfold canon. apply lo64_words. apply lo64_range. Qed.
Lemma hi64_canon : forall x, hi64 (canon x) = hi64 x.
Proof. intros. unfold canon. apply hi64_words; [apply lo64_range | apply hi64_range]. Qed.
Lemma mk128_canon : forall x, mk128 (hi64 x) (lo64 x) = canon x.
Proof.
  intros. unfold mk128, canon. pose proof (lo64_range x). pose proof (hi64_range x).
  rewrite Z.shiftl_mul_pow2 by lia. rewrite lor_disjoint_add; [lia|].
  - apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
    destruct (Z.lt_ge_cases i 64).
    + rewrite Z.mul_pow2_bits_low by lia. reflexivity.
    + replace (Z.testbit (lo64 x) i) with false; [apply Bool.andb_false_r|].
      symmetry. destruct (Z.eq_dec (lo64 x) 0) as [->|]; [apply Z.bits_0|].
      apply Z.bits_above_log2; [lia|]. apply Z.lt_le_trans with 64; [apply Z.log2_lt_pow2; lia|lia].
Qed.
Lemma canon_small : forall x, 0 <= x < 2^128 -> canon x = x.
Proof.
  intros x Hx. unfold canon, lo64, hi64, wrap64, ONES64. rewrite !land_W64, Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small (x / 2^64)) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (Z.div_mod x (2^64) ltac:(lia)). lia.
Qed.
Lemma canon_range : forall x, 0 <= canon x < 2^128.
Proof. intros. unfold canon. pose proof (lo64_range x). pose proof (hi64_range x). lia. Qed.

Lemma f128_mul_canon : forall a b, f128_mul (canon a) (canon b) = f128_mul a b.
Proof. ltac2:(KReplay.run1z (kr_t_F_fmt_fp_calls ()) [] "##{`p%1p%2p'2g0000S10Q10g000NS11!s1&lS12f1O!s5&2QS13!s1&kS14!s1%3KS15g003iS16g004FS17g004cS18g006IS19g006iS1:g008OS1;g00:4S1<f2O1O1S1=g00;dS1>g00<BS1?O1O2Q!s5%gS1@g00=LS1AQ!s%&@Q!sI$!s$$S1B!s,%CO2S1DQ1>!sF$A!s%L@!s%~!s%W!uP+O1S1E!s3,!s$~!s$-S1F!s/'G!wJ$!vB'!s=+HO2g00>1S1IQ18Q19Q1:Q1;Q1<f!sH&J!s]$!x3&!w]$KQ!st%GO2S1LO2O1S1Mg00>NS1N!sf$9g00@7S1OQ1JQ1=!tI&EO1S1PO2Q1PO2S1QQ1DQ1Kg00@US1RQ!yO$A3S1SO2S1Tf0Q1R!sf$!s6$UQ12!td-Vg00BZS1WO8Q!z|$!s+$4g00C8S1XQ!sv'CUS1YO2S1Zg00E<S1[O2S1\Q15Q1Xf0Q1W!u6%]!s8$7Q1ZQ1[!s9%^n010!s#$20000g00FcS1_g00HIS1`!t-%HfS1aO2S1bf0O2!tY/Q!tT&JQ!tO%c!t#$S1d!tJ%Q1V!tK&!tH'c!tH+e!tH1Q1_Q1`!sp$!t9$fQ1V!t:,X!sB$O!u0'S1g!tX%W!sI,5!sL'VQ1c!sB&S1hO1!t$'Q!sa$!s>&iQ!u[$JO!s6&j!t\3!tF2!uO'k!te&!tG5f0Q1Z!t-+lO1Q1iQ!s~;l!tc$Q!sS&m!s='hQ1mg00L7S1nQ1n!s:$0O2S1o!s1%!sN$nQ!s5$O2S1p!tI$9!v5$!{]%!#3`%q!tW+r!sW+Q1pg00LWS1sQ1T!v^%!t1&Q1pf1g00NES1t!sT't!sB%f1f0O4S1ug00NeS1v!t9'!s%+!~]0wf2O2O4i201pi214naHii224naLon20011!v#$120121122S1xi231xi245naClz!sK&3!sK'0124Q!td4!u8%4Q1WO4!w%-100!uK-0f1!ut-!v\%!vQ+R!~`&5!u-%y!{$$Q!vX-z!vX/Q1s!sY$y!}`&{!}`&!sd&|!vk3!u$-ug00OBQ1vf6f2O2Q1w!v?%54nbHii264nb!v:55126S1}i275nb!v597!v57{Q1|O4f2!v5C!#4r%!{C$!u~$9!u@%~!s5&:!s5$20!#4x%!s'&9Q1:Q20!#6+1!#6P&~!#6D221f5f4f1f0f2O8i287bSigHi1i29!s1$Lo1!uo01128129S22i2:6scale2!up01!up$:i2;7a!sq'<!s1$!sq6;12<i2=!sn%1!sn6=!}T01!s4<1!s43i2>6bIsNaNn0112>!sZ'i2?6a!s>,?!sr9!#3@,6Q17!#:2-f2O1!vd43!#:&%HO2S24Q!#:d0!#@}$!sX25!#:W$26!s-$!#7#$!x`0!s\%!t=$!xP/S27Q23Q25!|-%!t\%SO2S28Q12!s5%R!se+!s?$9Q!#BQ&!#:E1!#8j&!sl&YO2S2:!#7&%!#62$!sw&!#:<$2;!#8r%!sK&O!wU10S2<!#7p&!sx&aO2!sj&O2S2=!tJ91!tJ+>!tJ21!tJ-?!tJ'>!tJ:@!tJ,1!tJ-1!tJ%A!#8~2!u_+!tm&!#3Y$2B!#:K3!tU%2>!sI+CO1S2D!t<&27!#:R,2EQ!#:EB!uZ+!th&!s_&F!tE62O1Q2:!sI+GO1S2HQ!t2=2GQ1_!t_$!sV$I!s='CQ2I!#6c;2:!#6O+!#6L2!yh+O2Q1x!#8DI!s[,!#8I6S2J!#8LNf5!y2&!ts=!sN-!{S$KQ12f5!u&%}!#79I!s[,!#7=Rf9!}[%:!}[1!~Y,:!~Y6L!sE,9!sE6M!#78-!#6z6!#6m6!#6W6!#6Mn!#6C0!#69>S2NO3i2@1zpB012@Q11!v[$2f0O!s0%3!xZ'0Q1M!vo$!#HR%Q1T!#3y'U!#G<$!#4^1\Q2;Q!#G92!}A$b!zj-!sX/dQ1]Q!#FI7f!#GQ-!}'%g!~m1!}K2f0!#F6,2OO!#Dn?!sw%k!#G'<!u^&!#Eg'2P!sw@2PQ!#E\'2O!s2$!|H5r!|+4T!}yV!s[,!#CDX!#Bu4{f4!}FO!sV$!}A722!{b~!{bfQ2NO3!{]1!#:+%!{]2!#?>2f!#C72S2Q!#>_%RQ1HO2Q!#R@$!#4,0Jf!#D'/S2SQ2Q!|V$Rf0!#5f%!|`-Q!#>E?f0!#<t%U!#M_$2VQ!#>/+U!#O{&2W!|X6!|$$aO2S2X!}<<2?!}<:!#;Q,!#;q1!tW'Y!}L@!uL+!}Q,ZO!#Pa&2S!#=5-[!}dCQ!#=,/!}i:2U!sw+\O1Q!s|=2\Q1_!tQ$!sS$]!s='ZQ2]!#=#<U!#=#=!~+W2!~+=0!~+ZQ!#<QT!s[,!#<QQ~f8O!#<H3f8!|=4^Q!#L90!#<#~!#<#x!#3C70!#3C:!#K+$2R!#J]7f0!#JX7_Q23Q2Q!#C&+!y3&!~s22<Q!#Hz12VQ2?Q!~Z72X!}v3!#Gi<!|F,`!}W,_!}W/a!}WA!~h%!}W42HQ!s`=!#G<%_!t0&b!s='`Q2b!{U0!#EpMf4!#EkCf4!#6~%c!|;V!s[,!|;Pf8!#Ea62LQ2^!|$~!|$Y0!|$Zg00O_Q1!#<7326!#;m%!#T$00!#H-5d!#g^+!#S}6!sY$;!y|'!|K,eQ25Q2dQ!#SU,R!sV+SO2Q!#F`&!|W-@Q!#Q/+!#RS0!sP$YO2S2f!#RS1!sj&!th$!#<k$f!#RP7!#RM+!sX$a!tP+!{~,!#Pd60O1Q2f!zv&S2g!}@,e!}@/h!#R$D!u/'!tC+!}H-DQ!sh=2C!}H$e!t8&i!s='gQ2i!#;]<>!#;]=9!~u-!#;]K!s[+!#c%bf4O!#Q[H4!y@&S2jQ12f4!~sR!s[+!#Q[S8!{9%9!~x3M!|7,8!|74!#<;~!#<;~!#<;$O2!#dT%0O1O1g00P9S2k!s4$6Q1JQ2k!xj$6!#gK%!sL'QnS2l!sL'VQ2l!sL'!#zC%ScS2m!#r^%!s^'2Q2mf1f0O2O3ei2A1bpB012Ai2B1a!s1$Bo").
Qed.
Lemma f128_div_canon : forall a b, f128_div (canon a) (canon b) = f128_div a b.
Proof. ltac2:(KReplay.run1z (kr_t_F_fmt_fp_calls ()) [] "##x/p%1p%2p'2g0000S10Q10g000NS11!s1&lS12f1O!s5&2QS13!s1&kS14!s1%3KS15g003iS16g004FS17g004cS18g006IS19g006iS1:g008OS1;g00:4S1<f2O1O1S1=g00;dS1>g00<BS1?O1O2Q!s5%gS1@g00=LS1AQ!s%&@Q!sI$!s$$S1B!s,%CO2S1Dg00ULS1EO2g00W1S1F!s0$>1S1GQ18Q19Q1:Q1;Q1<f!sf&HQ1>Q!tB'!sl$IQ1EO2!s'$S1JO2O1S1Kg00XWS1L!sf$9g00@7S1MQ1HQ1=!t|$!tf$!s%/!tr+!t6%NO2Q1NO2S1OQ1DQ1Ig00@US1PQ!uw$A3S1QO2S1Rf0Q1P!t#$!s6$SQ12!t}-Tg00BZS1UO8Q!wL$!s+$4g00C8S1VQ!sv'CUS1WO2S1Xg00E<S1YO2S1ZQ15Q1Vf0Q1U!uO%[!s8$7Q1XQ1Y!s9%\n010!s#$20000g00FcS1]g00HIS1^!t-%HfS1_O2S1`f0O2!tY/Q!tT&HQ!tO%a!t#$S1b!tJ%Q1T!tK&!tH'a!tH+c!tH1Q1]Q1^!sp$!t9$dQ1T!t:,V!sB$M!u0'S1e!tX%U!sI,5!sL'T!sO$!tX'f!sM&S1gO1!t3'O!sC$!s>&hQ!uf$JO!s6&i!tg3!t-%g!sc$!sK'j!th/f0Q1X!t]>a!t:+kO1Q1jQ!t2;kQ1hg00L7S1lQ1l!s:$0O2S1m!s1%!sN$lQ!s5$O2S1n!t3$9!v5$>!|>$!|0&o!t@+p!sW+Q1ng00LWS1qQ1R!v^%!t1&Q1nf1g00NES1r!sT'r!sB%f1f0O4S1sg00NeS1t!t9'!s%+!{c-S1uf2O2O4i201pi213nhii223nlon20011!uf$120121122S1vi231xi244nclz!sJ&3!sJ'0124Q!ta4!u5%4Q1UO4!vg-100!uH-0f1!uq-!vY%!vN+P!~v&5!u'%w!z}$Q!vU-x!vU/Q1q!sY$w!}]&y!}]&!sd&z!vh3!u$-sQ1tg00OBf6f2O2Q1uO2O4!v%9{!utKyQ1zO4f2!utC!#4o%!{v$!ue$9!u#%|!s5&:!s5%}!#4\%!s'&!#65$}!#6%1!s>'|!#6A3~f5f4f1f0f2O8i257bSigHi1i264bLo1!uc01125126S20i276scale2!um01!um$7i287a!sn'94a!sn68129i2:!sk%1!sk6:!|s01!vJ01!sB?i2;6bIsNaNn0112;!sL'i2<6a!s>,<!sd9!~`-6Q17!#:%-f2O1!v^321!#9y%FO2S22Q!#:[0!#='$!sX23!#:N$24!s-$!#6]$!xZ0!s\%!t=$!xJ/S25Q21Q23!{g%!t\%QO2S26Q12!s5%P!se+!s?$7Q!#>W&!#9{1!#8H&!sl&WO2S28!#6U%!#5R$!sw&!#9r$29!#8P%!sK&O!wG10S2:!#7C&!sx&_O2!sj&O2S2;!tJ91!tJ+<!tJ21!tJ-=!tJ'<!tJ:>!tJ,1!tJ-1!tJ%?!#9|2!u_+!tm&!#3:$2@!#8J3!tU&M!tH'S2A!sT+BO!#:,&25!#:,,2C!#8l:2BQ1]!sS$!sN$D!td1!w4%28!sn+E!t\:2<!sI+FO1Q2D!t><FQ2C!#6A;28!#6,+!#6&2!ye+O2Q1v!#5+I!s[,!#8#6S2G!#8&Nf5!y/&!ts=!sN-!{P$HQ12f5!u&%!#70J!s[,!#74Rf9!}X%:!}X1!~V,:O!~V5I!sE,9!sE6J!#7/-!#6t6!#6g6!#6T6!#6Jn!#6@0!#66>S2KO3i2=1zpB012=Q11!v[$2f0O!s0%3!xZ'0Q1K!vo$!#H,%Q1R!#3v'S!#Fo$!#4[1ZQ29Q!#Fl2!}6$`!zj-!sX/bQ1[Q!#E|7d!#G+-!|i%e!~j1!}12f0Q!#E^+2LO1Q1h!}+<LQ!#E30!uO+X!t'=!#E7'2MO!#E7>2M!tH$!|H5p!|+4R!}yV!s[,!#BzX!#BS4yf4!}FO!sV$!}A720!{b~!{bfQ2KO3!{]1!#:%%!{]2!#?;2f0!~e4N!#>\%OQ1FO2Q!#R4$!#4,0H!{$%!#>V+PQ2N!|V$Pf0!#5f%Q!|`,Q!#>B?f0!#<q%R!#;&%SQ!#>++R!#OV&2T!|X6!z{$_O2S2U!}<<2=!}<:!td&!}A3M!tC'S2V!}L@!uL+!}Q,W!#=&+P!#=&-X!|_<WQ1]!sS$!sN$Y!}o72R!tNB!}t,ZO1Q2Y!t;<ZQ2X!#=#<R!#=#=Q!~+V!s[,!~+40!~+ZQ!#<QT!s[,!#<QQ|f8O!#<H3f8!|=4[Q!#L00!#<#~!#<#x!#3C70!#3C:!#K%$2O!#JZ7f0!#JU7\Q21Q2N!#C&+!y3&!~s22:Q!#Hw12SQ2=Q!~Z7!~P%!}v/!#Gf;2V!|/+]!}W,\!}W/^!|B<]!t;$\!sN&_!s='!#GD;!}c'S2`O1Q2_!t#<`Q2^!{]0!#ExMf4!#EsCf4!#7-%a!|CV!s[,!|CPf8!#Ei62IQ2[!|0~!|0=0!|0vg00O_Q1!#<?324!#;u%!#T,0!|U$!#381b!#gZ+!#T&6!sY$;!{A'!|S,cQ23Q2bQ!#SZ,P!sV+QO2Q!#Fh&!|_->Q!#Q4+!#RX0!sP$WO2S2d!#RX1!sj&!th$!#<s$d!#RU7!#RR+!sX$_!tP+O!#<@02A!}`-!#:e8!sg$M!t7+!|P'e!}d,c!}d/f!|c<e!}d$c!sN&g!s='F!tB:2d!sz+hO1Q2g!t#<hQ2f!#<%<<!#<%=7!ut-!#<%K!s[+!#c'bf4O!#R#H4!y\&S2iQ12f4!#37Q!s[+!#R#S8!{U%9!#3<2J!|S,8!|S4!#<_~!#<_~!#<_$O2!#do%0O1O1g00P9S2j!s4$6Q1HQ2j!xj$6!#gM%!sL'QnS2k!sL'TQ2k!sL'!#vj%Z@S2l!#r]%!s^'2Q2lf1f0O2O3ei2>1bpB012>i2?1a!s1$?o").
Qed.
Lemma f128_add_canon : forall a b, f128_add (canon a) (canon b) = f128_add a b.
Proof. ltac2:(KReplay.run1z (kr_t_F_fmt_fp_calls ()) [] "##]&p%1p%2p'2g0000S10Q10g000NS11!s1&lS12f1O!s5&2QS13!s1&kS14!s1%3iS15Q14Q14g00C8S16g00@US17g008OS18g00:4S19f2O1O1S1:g00CUS1;O2S1<g00BZS1=O2S1>Q16f0Q!s3%?g004FS1@g004cS1AQ!sS$[iS1BO2Q1BO2S1Cn010!s#$20000!tW%Q16Q1AQ17Q18Q19f1!tF%DQ!tA%E!sb&F!s-&G!sV$2!sP-H!tQ&Ig003KS1JQ1@Q1BQ1FO2O1S1K!tD1O2!tC$!tL/<g00E<S1LO2S1MQ1JQ1?O1S1NQ!ss&<Q1L!ss%O!ss1g00FcS1Pg00HIS1QQ!vN$HfS1RO2S1Sf!t=7E!st$S1T!t,$IO1!t5'E!t5+U!vH3PQ1QQ1DQ!s~%VQ1H!t#,6Q1Qf0g00@7S1W!t|'S1XO2!v9$!sd$!sQ%J!sT%Q1WQ1H!tk%W!s%$DQ1:O2g00]PS1YO2S1Z!sd&S1[O1!uN%JOS1\!th37g00_7S1]g00`]S1^Q1[O1g00;dS1_g00<BS1`O1O2f0O2!u+1Q1H!tL$!v0'a!u$/D!u[$S1b!u^1Q1<!sL+!uK2HQ1E!sB&O1S1cQ1b!sp$7!uV'S1d!s4$!uq$O2!zM60Q1cg00bAS1ef0Q1:!s|$D!vs$EO6S1f!sx$:f0!se3!s401!s4<101i206bIsNaNn0112!sL+i216a!s>,1!s>'Q1f!sg0!tx+5!yk-7Q18f2O1!|E&g!v@&6Q12!s=%!x9$h!y~$AQ1gQ!}N+!u=1S1i!s|-!}N&!#3^$!t#$j!}>&k!sg&!t/$1!t/+lQ!}6,kO2O1!}3Dg!xj$!s]$hO1S1m!sh'!s?%!sh3S1n!{t'!uf&RO2!u[&O2S1o!t/4j!t/,lO1S1p!t/'j!t/:q!t/,1!t/-1!t/%r!{#1!v|&W!t~+!|D's!},:!vL&!u#+t!}9'!t<&!uL$O2Q1Y!ss-u!s@+Q!}86Q1]Q1^Q!sL%_Q!||%!t1+O!}%2!tO&W!uw+!t3'v!u$$!tU&!uf+w!uf8g!s\+x!u[4!t/&j!sI+yO1S1zQ1w!}D'!ua37!v55{!}U;zQ1e!tU+!v1&!sc&!s}&gQ1jO6S1|!uF&2!t#0}!}m>0!}m?!}c1!}Y3|!}Y1S1~O3i221zpB0122Q11!u4$2f0O!s0%3!zd'!~#/>Q1hQ!#;n:GQ1?Q!#:mBMQ1mQ!#:E2!v#$S!u{+!sX1TQ1NQ!#9h7V!#:]-!xm0!#9Q?f0!t8-!#9='2!uo$:!z~>!sH%!z~Bf0Q!#8u1f0O2S21!tv8!#8y9f0!#8x/22Q21!ss$dQ17!u5-!zB:22!zB/:f0!#8p-23!#8p$!sk+!z-x23!z-1Q1~O3!z%1!{t&!z%;6!ua&;O2S24!vD&!#8n&24!#85$25!#8q5!sh'GQ1l!zND6!sr$LO2S26Q!#8''!s:&O1S27!z76!wg$RO2S28!zs=p!zs:!~m&!zx:W!t^,9!{'>!#7<'!yu$!#73/2:O1f0!{-?:O!#7-M!#A&2!#6w&2;!u6724!{89!su+!{=/<Q2;!#6q&!u>&!#6U:2<!{9,!{g%!st$D!vL$!{=$=Q1P!|%-!{<y=!{<F!#6?9!#@E,!zt&Q!#?t-25!#?t>nQ!#>w126Q1pQ!z[7!zQ%!yw0s!yX>f0!#=i82>O!#=iE!sL%!yaJ!{7/!x2+O2S2?!sT'!#=B:!yl+O1S2@Q2?!yL%!u20!yP<@!#=#:f0Q1gQ24O6S2AQ!#<gy2A!yI<g00O_!y;1!#DC-=!y8&@Q!#FK%!uU6!#G+0!z8$;O2S2B!#5u%C!#G+-!sE$!xJ$D!z6-C!z6?qQ!#D~+!z|+B!#F/'2DO!#P'&!s<&!sq3!#6,$!tk+!#F%%0!z\/v!#=;7!u#+!{2+!#E\&!s<$8!s<'!zq/E!s@+!zq?E!zq31!zq9!t6$W!uO+!#5\,!tR&!u>&S2F!sa'y!z~60O1Q2B!z~-GQ2F!#5L&!uD37!um3!{;;G!{;&!#E--!s`&!sz&jQ2BO6S2HQ1w!{@yH!{@1O2!#Xp%0O1O1g00P9S2I!s4$6Q1DQ2I!uI$!#Xl&!sL'QnS2J!sL'HQ2J!sL'!#[e%cjS2K!#YE%!s^'2Q2Kf1f0O2O3ei231b!|`$3i241a!s1$4o").
Qed.
Lemma f128_add_canon_l : forall a b, f128_add (canon a) b = f128_add a b.
Proof. ltac2:(KReplay.run1z (kr_t_F_fmt_fp_calls ()) [] "##J^p%1p'2g0000S10Q10g000NS11!s1&lS12f1O!s5&2QS13!s1&kS14!s1%3iS15Q14Q14g00C8S16g00@US17g008OS18g00:4S19f2O1O1S1:g00CUS1;O2S1<g00BZS1=O2Q16f0Q1=O2S1>g004FS1?g004cS1@Q!sP$[iS1AO2Q1AO2n010!s#$20000!tQ%Q16Q1@Q17Q18!u0%!t3$B!sW$S1C!s-$!sK$!uO&!t;$Dg003KS1EQ1?Q1AQ1CO2O1!t-1S1FO2!t0$!t9/<g00E<S1GO2Q1EQ1>O1Q!sm&<Q1G!sm5g00FcS1Hg00HIS1IQ!v+$HfS1JO2f0!t16BQ!t++D!t+,B!t+8S1KQ1HQ1I!uu+JO2!ub&O2S1L!t+'6Q1If0g00@7S1M!t{+2!v/$!si$!sN%E!sQ%Q1M!sl&!tq%M!s%$!t1&:O2g00]PS1N!si+S1O!sA$g00JOS1P!wr37g00_7S1Qg00`]S1RQ1OO1g00;dS1Sg00<BS1TO1!v2%!v4,!t[%!x&&M!u}+!tC'U!u1$!tf&!ul+V!ul1Q1<!u_+!u\2!t#&B!sw+WO1S1XQ1V!t#$7!uj/!s5$!v2+!zM80Q1Xg00bAS1Yf0Q1:!t0+!sm&<Q1BO6S1Z!t,$:f0!sm3!s4>!xi/101i206bIsNaNn0112!sL+i216a!s>,1!s>'Q1Z!sg0!u$+5!z:-!ug$2!|U+[!vT&!|M$2!|M+\!zP$@Q1[Q!}S<!|K7[!{@,\O1S1]!{C'[!{C8!{@,2!{@-2O1!t%,KQ!{I1!tv+M!s{+!{IE!s|+S1^!{Q28!t='!{P/_!s@+Q!{O6Q1QQ1RQ!sL%SQ!{;%!t1+!u1,UQ!zf1!u1+[!zk2!zL6!te+7!u95`!zX<Q1Y!t3+!u5&!z\1[!z\&a!|d&2!t#-!ze[!z[1!zQ3a!zQ1S1bO3i221zpB0122Q11!u1$!tn&0Q13!yh'!zw3f0!zr&c!v[&!zc+c!zcQc!zc&!z[+c!z[>f0!zVUc!zVC!zC1!#7#$!z>/dO1f0!z9?d!z9[c!z9C!t[%!yyGf0!yt3c!yt&eQ1H!sD%!yo~e!yo1Q1bO3!yj%g00O_!y\:B!ut&D!xg$C!#?\H0O!#6,&f!#?\%g!#?\-!sE$!w~$hQ!#?W+g!yh5!yT9!t=+f!#6;+hO!#>U'f!#68A!tL$!z`&0!z`/U!#5h;0!~w+O!#>8,0!x8+!zM3i!xR-!zR=i!zR31!zR1!zF'0!|4&f!|44!tR&!u>&S1j!sa'W!u>4!sm&f!se&O1S1kQ1j!{1,!uD17!um3!{F;k!{F&!{=/!s`&!sz&BQ1fO6S1lQ1V!{@yl!{@1O2Q18Q19!u/$1g00P!s1%6Q12!s=/Qn!s='!#II%cjS1m!sH&!~5%mf!#@h$3ei231b!|=$3i241a!s1$4o").
Qed.
Lemma f128_sub_canon : forall a b, f128_sub (canon a) (canon b) = f128_sub a b.
Proof. intros. unfold f128_sub. rewrite !lo64_canon, !hi64_canon. apply f128_add_canon_l. Qed.
Lemma f128_le_canon : forall a b, f128_le (canon a) (canon b) = f128_le a b.
Proof. intros. unfold f128_le. rewrite !lo64_canon, !hi64_canon. reflexivity. Qed.
Lemma fixunstfsi_a0_canon : forall a, fixunstfsi_a0 (canon a) = fixunstfsi_a0 a.
Proof. intros. unfold fixunstfsi_a0. rewrite !lo64_canon, !hi64_canon. reflexivity. Qed.

Lemma ulit_lo64 : forall x, bv_unsigned (Z_to_bv 64 (lo64 x)) = lo64 x.
Proof. intros. apply unsigned_lit. apply lo64_range. Qed.
Lemma ulit_hi64 : forall x, bv_unsigned (Z_to_bv 64 (hi64 x)) = hi64 x.
Proof. intros. apply unsigned_lit. apply hi64_range. Qed.

Local Open Scope bv_scope.






Definition leaf2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (R : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 R)) (Z_to_bv 64 (hi64 R)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.


Definition leaf1_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (r : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma letf2_callv : forall ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (X Y : Z),
  mem_inv psegs m ->
  evt psegs (leaf1_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (f128_le X Y) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 (lo64 Y)) (Z_to_bv 64 (hi64 Y)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x29a64) fc None m (seg_rom psegs)).
Proof.
  intros until Y. intros MI. eapply evt_mono. { eapply letf2_spec. exact MI. }
  intros ms' P. unfold letf2_post in P. rewrite !ulit_lo64, !ulit_hi64 in P.
  change (lo64 X + 2 ^ 64 * hi64 X)%Z with (canon X) in P. change (lo64 Y + 2 ^ 64 * hi64 Y)%Z with (canon Y) in P.
  rewrite f128_le_canon in P. exact P.
Qed.


Lemma letf2_callv0 : forall ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (X : Z),
  mem_inv psegs m ->
  evt psegs (leaf1_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (f128_le X F128_ZERO) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 0) (Z_to_bv 64 0) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x29a64) fc None m (seg_rom psegs)).
Proof. intros. change (Z_to_bv 64 0) with (Z_to_bv 64 (lo64 0)) at 1. change (Z_to_bv 64 0) with (Z_to_bv 64 (hi64 0)) at 1. apply letf2_callv. assumption. Qed.

Lemma fixunstfsi_callv : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (X : Z),
  mem_inv psegs m ->
  evt psegs (leaf1_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (fixunstfsi_a0 X) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2abe4) fc None m (seg_rom psegs)).
Proof.
  intros until X. intros MI. eapply evt_mono. { eapply fixunstfsi_spec. exact MI. }
  intros ms' P. unfold fixunstfsi_post in P. rewrite !ulit_lo64, !ulit_hi64 in P.
  change (lo64 X + 2 ^ 64 * hi64 X)%Z with (canon X) in P. rewrite fixunstfsi_a0_canon in P. exact P.
Qed.


Lemma floatsitf_callv : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (v i : Z),
  mem_inv psegs m -> (0 <= v < 2^64)%Z -> v = sext32 i ->
  evt psegs (leaf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (f128_of_i32 i) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2a22c) fc None m (seg_rom psegs)).
Proof.
  intros until i. intros MI Hv Hi. eapply evt_mono. { eapply floatsitf_spec; [exact MI|]. rewrite unsigned_lit by lia. exact Hi. }
  intros ms' P. exact P.
Qed.

Lemma floatsitf_callp : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (i : Z),
  mem_inv psegs m -> (0 <= i < 2^31)%Z ->
  evt psegs (leaf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (f128_of_i32 i) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 i) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2a22c) fc None m (seg_rom psegs)).
Proof. intros until i. intros MI Hi. apply floatsitf_callv; [exact MI | lia |]. rewrite sext32_small by lia. reflexivity. Qed.

Lemma floatunsitf_callv : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (v u : Z),
  mem_inv psegs m -> (0 <= v < 2^64)%Z -> v = sext32 u ->
  evt psegs (leaf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (f128_of_u32 u) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2ac78) fc None m (seg_rom psegs)).
Proof.
  intros until u. intros MI Hv Hu. eapply evt_mono. { eapply floatunsitf_spec; [exact MI|]. rewrite unsigned_lit by lia. exact Hu. }
  intros ms' P. exact P.
Qed.


Lemma sext32_idem : forall z, sext32 (sext32 z) = sext32 z.
Proof. intros. apply sext32_congr. apply sext32_low. Qed.
Lemma floatunsitf_callfix : forall ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (Y : Z),
  mem_inv psegs m ->
  evt psegs (leaf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (f128_of_u32 (f128_to_u32 Y)) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (fixunstfsi_a0 Y)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2ac78) fc None m (seg_rom psegs)).
Proof.
  intros until Y. intros MI. apply floatunsitf_callv; [exact MI | |].
  - unfold fixunstfsi_a0. apply sext32_range.
  - unfold f128_to_u32, M32. rewrite sext32_landM32. unfold fixunstfsi_a0. symmetry. apply sext32_idem.
Qed.


Lemma extenddftf2_callv : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (D : Z),
  mem_inv psegs m -> (0 <= D < 2^64)%Z ->
  evt psegs (leaf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (bvmap_set 10 (Z_to_bv 64 D) F) fc (f128_of_d D) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        (bvmap_set 10 (Z_to_bv 64 D) F) (Z_to_bv 64 0x297b0) fc None m (seg_rom psegs)).
Proof.
  intros until D. intros MI HD. eapply evt_mono. { eapply extenddftf2_spec. exact MI. }
  intros ms' P. unfold extenddftf2_post in P. rewrite freg_get_same, unsigned_lit in P by lia. exact P.
Qed.


Definition call2_post (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (K : Z) (R : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 R)) (Z_to_bv 64 (hi64 R)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(q - K, q)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' (q - K) q.

Lemma multf3_callq : forall ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q X Y : Z),
  stk psegs m (q - 80) q -> mem_inv psegs m -> (4096 <= q < 2^64)%Z ->
  evt psegs (call2_post ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 80 (f128_mul X Y) m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 (lo64 Y)) (Z_to_bv 64 (hi64 Y)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x29b2c) fc None m (seg_rom psegs)).
Proof.
  intros until Y. intros ST MI Hq.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  eapply evt_mono. { eapply (multf3_spec ra (Z_to_bv 64 q)); rewrite ?Eq; eauto; lia. }
  intros ms' P. unfold multf3_post in P. rewrite !Eq, !ulit_lo64, !ulit_hi64, !mk128_canon, f128_mul_canon in P. exact P.
Qed.

Lemma divtf3_callq : divtf3_stmt -> forall ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q X Y : Z),
  stk psegs m (q - 112) q -> mem_inv psegs m -> (4096 <= q < 2^64)%Z ->
  evt psegs (call2_post ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc 112 (f128_div X Y) m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 (lo64 Y)) (Z_to_bv 64 (hi64 Y)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2ae0c) fc None m (seg_rom psegs)).
Proof.
  intros DS. intros until Y. intros ST MI Hq.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  eapply evt_mono. { eapply (DS ra (Z_to_bv 64 q)); rewrite ?Eq; eauto; lia. }
  intros ms' P. unfold divtf3_post in P. rewrite !Eq, !ulit_lo64, !ulit_hi64, !mk128_canon, f128_div_canon in P. exact P.
Qed.


Definition calla_post (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (R : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fc' m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 R)) (Z_to_bv 64 (hi64 R)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ munch [(q - 48, q)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ frm0 fc'
    /\ stk psegs m' (q - 48) q.

Lemma addtf3_callq : forall ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q X Y : Z),
  stk psegs m (q - 48) q -> mem_inv psegs m -> frm0 fc -> (48 <= q < 2^64)%Z ->
  evt psegs (calla_post ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (f128_add X Y) m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 (lo64 Y)) (Z_to_bv 64 (hi64 Y)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2a3dc) fc None m (seg_rom psegs)).
Proof.
  intros until Y. intros ST MI FRM Hq.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  eapply evt_mono. { eapply (addtf3_spec ra (Z_to_bv 64 q)); rewrite ?Eq; eauto. }
  intros ms' P. unfold addtf3_post in P. rewrite !Eq, !ulit_lo64, !ulit_hi64 in P.
  change (lo64 X + 2 ^ 64 * hi64 X)%Z with (canon X) in P. change (lo64 Y + 2 ^ 64 * hi64 Y)%Z with (canon Y) in P.
  rewrite f128_add_canon in P. exact P.
Qed.

Lemma subtf3_callq : forall ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q X Y : Z),
  stk psegs m (q - 48) q -> mem_inv psegs m -> frm0 fc -> (48 <= q < 2^64)%Z ->
  evt psegs (calla_post ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (f128_sub X Y) m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 (lo64 Y)) (Z_to_bv 64 (hi64 Y)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2a3cc) fc None m (seg_rom psegs)).
Proof.
  intros until Y. intros ST MI FRM Hq.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  eapply evt_mono. { eapply (subtf3_spec ra (Z_to_bv 64 q)); rewrite ?Eq; eauto. }
  intros ms' P. unfold addtf3_post in P. rewrite !Eq, !ulit_lo64, !ulit_hi64 in P.
  change (lo64 X + 2 ^ 64 * hi64 X)%Z with (canon X) in P. change (lo64 Y + 2 ^ 64 * hi64 Y)%Z with (canon Y) in P.
  rewrite f128_sub_canon in P. exact P.
Qed.


Definition frexpl_postq (ra : word) (q : Z) (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (P x E : Z) (rest : list cell) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists x' e' t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 x')) (Z_to_bv 64 (hi64 x')) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(q - 32, q); (P, P + 4)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' (q - 32) q
    /\ rw_cells psegs m' P (C4 (Z_to_bv 64 e') :: rest)
    /\ frexpl FREXPL_FUEL x E = Some (x', e').

Lemma frexpl_callq : forall ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (q P X E : Z) (rest : list cell),
  stk psegs m (q - 32) q -> mem_inv psegs m ->
  rw_cells psegs m P (C4 (Z_to_bv 64 E) :: rest) ->
  (P + 4 + Z.of_nat (cells_size rest) <= q - 32 \/ q <= P)%Z -> (32 <= q < 2^64)%Z -> (0 <= P < 2^64)%Z ->
  (Z.land (Z.shiftr (hi64 X) 48) 0x7fff <> 0%Z \/ f128_le X F128_ZERO = 0%Z) ->
  evt psegs (frexpl_postq ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc P (canon X) E rest m)
    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) (Z_to_bv 64 P) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2998c) fc None m (seg_rom psegs)).
Proof.
  intros until rest. intros ST MI CE SEP Hq HP PRE.
  assert (Eq : bv_unsigned (Z_to_bv 64 q) = q) by (apply unsigned_lit; lia).
  assert (Ep : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
  pose proof (rw_cells_bound _ _ _ _ CE) as BR. cbn [cells_size csize] in BR.
  apply (proj1 (rw_cells_app psegs _ _ [_] _)) in CE. destruct CE as [CE CR]. cbn [cells_size csize Nat.add] in CR.
  change (Z.of_nat 4) with 4%Z in CR.
  eapply evt_mono.
  { eapply (frexpl_spec ra (Z_to_bv 64 q)); rewrite ?Eq, ?Ep, ?ulit_lo64, ?ulit_hi64; eauto; try lia.
    cbv zeta. change (lo64 X + 2 ^ 64 * hi64 X)%Z with (canon X). rewrite hi64_canon.
    unfold F128_ZERO in *. rewrite <- (f128_le_canon X 0) in PRE. replace (canon 0) with 0%Z in PRE by reflexivity. exact PRE. }
  intros ms' Q. unfold frexpl_post in Q. rewrite !Eq, !Ep, !ulit_lo64, !ulit_hi64 in Q.
  destruct Q as (x' & e' & t0' & t1' & t2' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU & WM & MI' & ST' & CE' & HF).
  unfold frexpl_postq. exists x', e'. repeat (lazymatch goal with |- ex _ => eexists end).
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|]. split; [|exact HF].
  apply (proj2 (rw_cells_app psegs _ _ [_] _)). split; [exact CE'|]. cbn [cells_size csize Nat.add]. change (Z.of_nat 4) with 4%Z.
  eapply rw_cells_transport; [exact CR | exact MU | exact WM |]. cbn [disjoint_from]. split; [lia|]. split; [lia|exact I].
Qed.





Lemma signbitl_canon : forall x, signbitl (canon x) = signbitl x.
Proof. intros. unfold signbitl. rewrite hi64_canon. reflexivity. Qed.
Lemma fpclassifyl_canon : forall x, fpclassifyl (canon x) = fpclassifyl x.
Proof. intros. unfold fpclassifyl. rewrite lo64_canon, hi64_canon. reflexivity. Qed.

Definition signbitl_postv (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (r : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' =>
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegs)
    /\ munch [] m m /\ wmono psegs m m /\ mem_inv psegs m.
Lemma signbitl_callv : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (X : Z),
  mem_inv psegs m ->
  evt psegs (signbitl_postv ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (hi64 X)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (signbitl X) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x29940) fc None m (seg_rom psegs)).
Proof.
  intros until X. intros MI. eapply evt_mono. { eapply signbitl_spec. exact MI. }
  intros ms' P. unfold signbitl_post, signbitl_postv in *. rewrite !ulit_lo64, !ulit_hi64 in P.
  change (lo64 X + 2 ^ 64 * hi64 X)%Z with (canon X) in P. rewrite signbitl_canon in P. exact P.
Qed.

Definition fpclassifyl_postv (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (r : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegs)
    /\ munch [] m m /\ wmono psegs m m /\ mem_inv psegs m.
Lemma fpclassifyl_callv : forall ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (X : Z),
  mem_inv psegs m ->
  evt psegs (fpclassifyl_postv ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (fpclassifyl X) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 X)) (Z_to_bv 64 (hi64 X)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x29948) fc None m (seg_rom psegs)).
Proof.
  intros until X. intros MI. eapply evt_mono. { eapply fpclassifyl_spec. exact MI. }
  intros ms' P. unfold fpclassifyl_post, fpclassifyl_postv in *. rewrite !ulit_lo64, !ulit_hi64 in P.
  change (lo64 X + 2 ^ 64 * hi64 X)%Z with (canon X) in P. rewrite fpclassifyl_canon in P. exact P.
Qed.


Lemma lo64_flip_sign : forall x, lo64 (Z.lxor x F128_SIGNBIT) = lo64 x.
Proof.
  intros. unfold lo64, wrap64, ONES64, F128_SIGNBIT. change 18446744073709551615%Z with (Z.ones 64).
  change 0x80000000000000000000000000000000%Z with (2^127)%Z.
  apply Z.bits_inj'. intros i Hi. rewrite !Z.land_spec.
  destruct (Z.lt_ge_cases i 64).
  - rewrite Z.lxor_spec, Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec 127 i); [lia|]. now rewrite Bool.xorb_false_r.
  - rewrite Z.ones_spec_high by lia. now rewrite !Bool.andb_false_r.
Qed.
Lemma hi64_flip_sign : forall x, hi64 (Z.lxor x F128_SIGNBIT) = Z.lxor (hi64 x) 9223372036854775808.
Proof.
  intros. unfold hi64, wrap64, ONES64, F128_SIGNBIT. change 18446744073709551615%Z with (Z.ones 64).
  change 0x80000000000000000000000000000000%Z with (2^127)%Z. change 9223372036854775808%Z with (2^63)%Z.
  apply Z.bits_inj'. intros i Hi. rewrite Z.lxor_spec, !Z.land_spec, !Z.shiftr_spec, Z.lxor_spec, !Z.pow2_bits_eqb by lia.
  destruct (Z.lt_ge_cases i 64).
  - rewrite Z.ones_spec_low by lia. rewrite !Bool.andb_true_r.
    destruct (Z.eqb_spec 127 (i + 64)), (Z.eqb_spec 63 i); try lia; reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite !Bool.andb_false_r. destruct (Z.eqb_spec 63 i); [lia|reflexivity].
Qed.
