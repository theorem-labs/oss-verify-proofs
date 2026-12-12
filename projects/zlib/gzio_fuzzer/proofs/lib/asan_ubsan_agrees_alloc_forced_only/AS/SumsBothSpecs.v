(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/AS/SumsBothSpecs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 1 of its 165 lines of code is new or changed and 1 line of the source is left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_both.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare RefMemcpyLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SumsBothSpecs () := KReplay.lz_vm "##KlC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS<RefMemcpyLib5keepsC!tx+4Init5Logic3notI!s?72eq00K!u-D!vC>1Z!sD/!t%-4True01C46Stdlib5Lists4List2In!t\29Datatypes3nat00C:!vFp:AxSymExec33AX24ridx!t1r8AsanPlan2AP<caller_saved!t6r?!uA,Sound4AX2S:ridx_range!xn3Peano2ltK!w7@2!sEA1!yl88eq_ind_rC!yW@7Z_to_bvC5!xx&6ZArith6BinInt1Z6of_na!z_-!~&60!z}83and!sA/!z[60!tkA;bv_unsigned!sPA5bv_eqK!|T;1!xVrA!yf'!xT$Sums4APSX;reg_of_ridx!tZ:x!}G4!x<,4lis!x\?!sF%!~/9!w3$!~-,9micromega;ZifyClasses;rew_iff_rev!#3x8or!x;:5False00!#3r?2!tNB8or_morph!sNB5mkrel!{=87iff_sym!zn34Znat5Nat2Z7inj_iff!{}9!uu%fl!tQB7!vI&!sMB9not!uI&!|O;2lt!t{>6inj_!sH@9is_nonneg!t1>eI!tv5:ZM!u%,!sW$!{_$!xO4!yw30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#3,=!ur$!#3m<6option02!utF7!sJF6!uJI!w3G3!sqI5!y,<8B!sq&!sH6!{v-CZ!sT$Checker_sou!yb?bool!#5P-!sF81!t@A=!t@0!sR6!|R&4f!{=5!#92+!#Ey~b;callee_kept!#6:76!#?9$K!#90:2!s@<!#<n~!#<n,7kept_ok".
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import SumsLib AsanIMemsetB AsanIMemcpyB AsanMemIsZeroB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import MemsetLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require AsanMemsetB AsanMemset_codeB AsanMemcpyBaseB AsanMemcpyB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlanCore AsanPlan AsanPlanSound.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanTablesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanPlanSoundSums.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation ASEGS := Tgt_gzio_fuzzer_both.M.loaded_segments (only parsing).

Lemma kept_ok_of_regs_agree : forall (clob : list reg) regs regs',
  (forall r, In r clob -> In (AX2.ridx r) AP.caller_saved) ->
  regs_agree (fun r => In r clob) regs regs' -> APSX.kept_ok regs regs'.
Proof. intros clob regs regs' Hsub Hag r Hr0 Hnin. apply Hag. intros Hin. apply Hnin. apply Hsub. exact Hin. Qed.

#[local] Ltac in_list := cbn [In]; repeat (first [left; (reflexivity || (apply bv_eq; reflexivity)) | right]).

#[local] Ltac clob_sub :=
  let r := fresh "r" in let H := fresh "H" in
  intros r H; cbn [In] in H;
  repeat (destruct H as [<-|H]; [in_list|]); destruct H.

Lemma imemset_clob_sub : forall r, In r imemset_clob -> In (AX2.ridx r) AP.caller_saved.
Proof. unfold imemset_clob. clob_sub. Qed.
Lemma imemcpy_clob_sub : forall r, In r imemcpy_clob -> In (AX2.ridx r) AP.caller_saved.
Proof. unfold imemcpy_clob. clob_sub. Qed.
Lemma memisz_clob_sub : forall r, In r memisz_clob -> In (AX2.ridx r) AP.caller_saved.
Proof. unfold memisz_clob. clob_sub. Qed.
Lemma ms_clob_sub : forall r, In r ms_clob -> In (AX2.ridx r) AP.caller_saved.
Proof. unfold ms_clob. clob_sub. Qed.

Lemma kept_ok_of_keeps : forall regs regs', keeps regs regs' -> APSX.kept_ok regs regs'.
Proof.
  ltac2:(KReplay.run1z (kr_t_SumsBothSpecs ()) [] "#&Fdp%1p%2p%3p%4p%5p%6p%7p%8p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1!s$$2S1;Q1;g003Lf1f0O2Q16Q15O1S1<g004nS1=g005GS1>Q1<f0g005aS1?Q!tH$6DS1@g006bS1AO3S1BO3S1CO1Q!s]$7>S1Dg007US1Eg0084S1Ff1O1g009WO3O1f3f2g00;?f2!s<$<nS1GQ1F!s5&=FS1HQ!s%~Hg00=eS1I!vE%JO1S1KO1S1LO1S1MO1S1NO1S1OO1S1PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\O1S1]O1S1^O1S1_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO1S1gO1S1hO2Q1>Q1EQ1Ff3O1Q1IO3S1if3g00>DS1jQ!wt$>bS1k!w_%?HS1lQ!uM$2S1mQ1<Q1Ci201rpB0120g00?hS1nQ16f0O1Q16!w]&@FS1o!t<$6f2O1!y'$3Q1>g00@aS1pg00A?S1qf3f2O2Q!s/$1O2O3S1rpB1000!sc$pQ1qf2f1!sI%2f0O2!sm$Q16f3O1!sA$3!sV%S1sQ1r!sB&4!y%%!sB'g00Aif2!tT%f0n20010!s#$12!s-%0i212b2!uL$1i222b1!s2$2i231n!s1$3S1tQ!ua3Q1spB1121!s+$2!s+$3S1uf0Q15Q1mQ1Bg00BMS1v!uD%!s=$BO2O2O4i241HpB2124f4g00BgS1wf4Q1If0O3O6O1i251X!tL$5Q1=Q1iO1S1xeQ1xg00DY!x:$EQ1oQ1DQ1E!|e$E3S1y!s<$JQ!s/&K!s/'L!s/'P!s/'Q!s/'Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!s/'a!s/'b!s/'cg00ESS1zQ1EO1O3!s$?S1{O3S1|!z],5O!wr$O2i261k!ux$6S1}Q1Ff4!yw$F3!uj%!s8&Q!sh%~!sh,!s;$!s,$O3g00FNg00G9S20!sI'J!sE+S21Q!s>,K!s>-2!s>-L!s>-3!s>-P!s>-4!s>-Q!s>-5!s>-Z!s>-6!s>-[!s>-7!s>-\!s>-8!s>-]!s>-9!s>-^!s>-:!s>-_!s>-;!s>-`!s>-<!s>-a!s>-=!s>-b!s>->!s>-c!s>-?g00GSS2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO!wN+pg00H0S2O!#:4,2PQ1l!tK'1S2QO3S2R!sX+Q2OQ11!sS+SQ!sG%T!sG17O1S2U!sB&V!sB18O1S2W!sB&X!t#4!sa$YO1S2Z!sJ&[!sJ12Q2Y!tK%\!sG&]!sk3!sG'^!sG&_!sh312Q14O1S2`!sO%a!sO&b!sp4!sG&c!sG&d!sp41!sp&e!sO%f!sO&g!sp4!sG&h!sG&i!tb72!vz/jO1S2k!s2%l!s\&m!s}4!sG&n!sG&o!to6!sp%p!sO%q!sO&r!sp4!sG&s!sG&tQ!z/%uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2g00HNS34Q21Q2NQ2RQ33g00I6S35!{U$p!{^%O1!z;$>Q1pO1!s?$Eg00I[!tw&1l!#8t$lf0O1!#:Y%E!#9~$g00J8!#Ad$O3i271ypB0127i281x!s1$8S36Q1JQ2PQ!#95$2PO2!{O&Q2Q!s;'QO2S37O<Q34Q22Q2MQ2TQ32Q!tw?36Q1KQ2S!sj'S!t#0!st+3Q2LQ2VQ31!stDLQ2U!st'U!st94Q2KQ2XQ30!stDPQ2W!st'W!st95Q2JQ2[Q2~!stDQQ2Z!st'Z!st96Q2IQ2]Q2}!stDZQ2\!st'\!st97Q2HQ2_Q2|!stD[Q2^!st'^!st98Q2GQ2bQ2{!stD\Q2a!st'a!st99Q2FQ2dQ2z!stD]Q2c!st'c!st9:Q2EQ2gQ2y!stD^Q2f!st'f!st9;Q2DQ2iQ2x!stD_Q2h!st'h!st9<Q2CQ2mQ2w!stD`Q2l!st'l!st9=Q2BQ2oQ2v!stDaQ2n!st'n!st9>Q2AQ2rQ2u!stDbQ2q!st'q!st9?Q2@Q2tQ2@!stDcQ2s!st's!st4g00J[S38Q2@O1O6!s$?g00K9S39Q1=!t:%!sq'1IO3S3:O1!s@'pQ2QQ1@O3S3;O1S3<g00K`S3=Q3:Q3;!u%D!tp-Q1IQ1@!u6&1@O2O<O3f0O4Q3<Q39Q!#O\$5O1Q1hO2g00LIS3>!sw$!s=$O1S3?Q2OQ1:O1S3@O2S3A!tO-GQ1lQ3>g00Le!sp'3?!t>&3?O2Q1hQ3!tO'3!tO$f2O4Q3A!tM$!#A_-HQ1IO1Q1Ff6O1O3S3B!sC-M!s>-C!s>-N!s>-D!s>-O!s>-E!s>-R!s>-F!s>-S!s>-G!s>-T!s>-H!s>-U!s>-I!s>-V!s>-J!s>-W!s>-K!s>-X!s>-L!s>-Y!s>-M!s>-d!s>-N!s>-e!s>-O!s>-f!s>-P!s>-g!s>-Q!#>F$3RO2S3SO2S3TO2S3UO2S3VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]O2S3^O2S3_O2S3`O2S3a!{4%!t>&!#?g$3!zh&!tF%1S3bO3S3c!sK14O1S3dQ!sB%e!sB02jO1S3f!sB&!#B]3!#B6+3hO1S3i!sO&j!sk1`O1S3k!sB&l!sB1eO1S3m!sB&n!sB1kO1S3o!sB&p!sB1pO1S3q!sB&!#BU12Q!t]%sO1S3t!sJ&u!u33!sJ%vO1S3w!sJ&x!sJ19O1S3y!sB&z!us48!up%{!sG&|!tS4s!sG%}!sG&~!tP4!sG%40!sG%41!sh4v!sG%2!sG&3!sh4!sG&4!sG&5!ym%46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4!s]$AO2S4BO2S4CO2S4DO2S4EO1S4FQ3=Q3aQ4EQ34Q3BQ3`Q3cQ4D!#5oC!#3h%!zK+vQ!zY,!#8%$6O1Q3b!#4]&bO2S4G!#9&$3CQ3_Q3eQ4C!t6DMQ3d!sj'd!t#0!st+DQ3^Q3gQ4B!stDNQ3!#>F&3f!st9EQ3]Q3jQ4A!stDOQ3i!st'i!st9FQ3\Q3lQ4!#;dDRQ3k!st'k!st9GQ3[Q3nQ4?!stDSQ3m!st'm!st9HQ3ZQ3pQ4>!stDTQ3o!st'o!st9IQ3YQ3rQ4=!stDUQ3!#?<&3q!st9JQ3XQ3uQ4<!stDVQ3t!st't!st9KQ3WQ3xQ4!#>/DWQ3w!st'w!st9LQ3VQ3zQ4:!stDXQ3y!st'y!st9MQ3UQ3|Q49!stDYQ3{!st'{!st9NQ3TQ3~Q48!stDdQ3}!st'}!st9OQ3SQ41Q47!stDeQ40!st&40!st9PQ3RQ43Q46!stDfQ42!st'2!st9QQ2@Q45!#ENFgQ44!st'4!st6!#EIFO6O3f4O4Q4Fg00MGQ1Ff7O!#h@$MlS4HQ1@!tF$!s=&O2p-0!tb$zg00NHS4I!sR$O4Q!s0'TQ1pf1O2g00P2!t|$g00PPS4Jg00Q4S4K!s;'Q_S4Lg00R>S4MQ4Mg00R^S4Ng00S>S4OQ!sQ&Q4LQ!sG$Q!sB%bS4P!#]O$TMS4Q!t]$@O2S4Rg00U0g00UW!s;$3O2S4SO4g00V:S4TO7g00VZS4UQ4MO1Q4J!t1:W<S4V!sB;`S4W!sB7Q!u$9Q!t{$Q!tv%!#9A'g00XDS4XQ4SO4Q4TO7Q!s|]3dO2Q!srkf!srni!srnk!srnm!srno!srnq!srnt!srnw!srny!srn{!srn}!srm40!srn2!srn4!sr2g00Xk!s]7f3O6S4YO7!s$B6Q!#6J@!tdBSg00YO!wH'@O2!uZ+!s|BV!t;W!uq$R!t1&!u1/!#7u\P!wcm2S!srnU!srnW!srnZ!srn\!srn^!srna!srnc!srn!#=om2h!srnl!srnn!srn!#<{m2s!sr4!#6ZB8!s$%g00Z6!t-,NO2g00ZXf0f2Q1vg00[JS4Zg00[jS4[O2Q1>Q!s6$\Jf0f2O2Q4[O3dg00]6Q1pQ1@f1O3O4i294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!$19$<i2=4__p!s4%=!#J0%4HQ1@f0!$#@,!#Fl&f1O!#[Q,3d!s62f!s62i!s62k!s62m!s62o!s62q!s62t!s62w!s62y!s62{!s62}!s6140!s622!s624f1O3f2O!s$BQ2@!$6V%3>f2Q3@!x'%1pf3Q1@O3!sF,!vn,Pf4!t9/2S!s62U!s62W!s62Z!s62\!s62^!s62a!s62c!s62f!s62h!s62l!s62n!s62q!s62sf4O3f5!vWA!v4%!s+812<!s+$=f0Q2!#Qo&9O1O1f1f2f3f4O6i2>7__arith!{B$>i2?4cstr!s4$?i2@5Hnin0!s5$@i2A4Hrr!s4%Ai2B3Hr1!s3$BO4Q1~eQ1vQ1!#q`&O2O4O4g00]US4\!s>$}O2Q!s1&!$8f$!$6R,6!$6R&!$6M$Q1DQ1<f6g00]oS4]O3f0!s\68!s\'!$9]+!$6l$!sI,9!}'&!sw%:Q!sr'!sS$3!sS2<O1!wM$1jQ1<Q1kQ15Q1lf5O1O2S4^!s;$!sn$0!sn$!$?N$!w{'EQ1Jf5!x3,EQ1K!s62L!s62P!s62Q!s62Z!s62[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%@!zR?!v@%!v[,6!#gU$y!s;$?Q15!#gy+AO3S4_!sB1P!s=&`!s=1S!s=&a!s=1U!s=&b!s=1W!s=&c!s=1Z!s=&d!s=03k!s=&e!sT1\!s=&f!s=1^!s=&g!s=1a!s=&h!s=1c!s=&i!s=1f!s=&j!s=1h!s=&k!s=1l!s=&l!s=1n!s=&m!s=1q!s=&n!s=1s!s=&oQ1zQ1<O!$A,AO3O3S4pO3f1!{D,6O3g00_WS4q!s8%!s+$!sD%Ff@!}D%!xo31!xo$4pO3S4ri2C3HrkpB112C!~J'!sg'?O1Q1J!t2$`3S4s!s@$<Q4_!ss+Q1J!}B%t!zV,<Q4`Q4tO3S4u!s:-aQ!sK2b!s73c!s73d!s73e!s73f!s73g!s73h!s73i!s73j!s73k!s73l!s73m!s73n!s73o!s7&!}Q@O2S4vO2g00`MS4wQ4uQ4vQ1tQ!$J2&!vg$!#dw%!$J,$4t!s_$4!$J$$O3!xM+4t!xA$e!x2$Cf7f0f2O7!s4$4f0O!$F3/f6O!#3L-L!s62P!s62Q!s62Z!s62[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!#5\@!uu/7!uu2!s61P!s62Q!s62Z!s62[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!uu>!~`38!~`+f!v4-8O3Q!#3N%K!s+$!s?%FfB!#3N%4r!#3,8AO1Q1KO3Q!#3$8K!#3$$x!u',!#3$$xO3S4y!s:-a!s:&z!s:-bQ!s_2c!s73d!s73e!s73f!s73g!s73h!s73i!s73j!s73k!s73l!s73m!s73n!s73o!s7&!zx@S4{O2S4|O2Q4sQ4yQ4|Q4wQ4zQ4{!#32/aQ4x!#320x!sh$!#32,!#34+x!#34/9f0f4!#349L!y/$!s6,P!s62Q!s62Z!s62[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!|,?!uc/9!uc2!s61Q!s62Z!s62[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!uc<!~h3:!~h6Lf:!~h,L!s+$!s?%FfD!~hBCO1Q1L!~h<L!~h%}!u%,!~h%}O3S4~!s:-a!s:%50!s:-b!s:&1!s:-cQ!ss2d!s73e!s73f!s73g!s73h!s73i!s73j!s73k!s73l!s73m!s73n!s73o!s7&!zg>S5!s'$3O2S54!~n&~Q54Q4sQ50Q53Q4wQ51Q52!~w0bQ4}!~w1}!sv$!~w0!~y,}!~y0;f0f6!~y:P!y@$!s6,Q!s62Z!s62[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!|+=!uQ/;!uQ2!s61Z!s62[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!uQ:!~U3<!~U6Pf<!~U,P!s+$!s?%FfF!~UBEO1Q1P!~U<P!~U$5!#Qq,!~U$55O3S56!s:-a!s:&7!s:-b!s:&8!s:-c!s:&9!s:-dQ!t/2e!s73f!s73g!s73h!s73i!s73j!s73k!s73l!s73m!s73n!s73o!s7&!zV<S5:O2S5;O2S5<O2S5=!~[%56Q5=!s/$7Q5<!s/$8Q5;!~d$9Q5:!~d0cQ55!~d05!#]c$!~d2!~f+55!~f0=f0f8!~f:Q!yQ$!s6,Z!s62[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!|';!u?/=!u?2!s61[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!u?8!~B3>!~B6Qf>!~B,Q!s+$!s?%FfH!~BBGO1Q1Q!~B<Q!~B%>!t},!~B%>O3S5?!s:-a!s:&@!s:-b!s:&A!s:-c!s:&B!s:-d!s:&C!s:-eQ!tC2f!s73g!s73h!s73i!s73j!s73k!s73l!s73m!s73n!s73o!s7&!zE:S5DO2S5EO2S5FO2S5GO2S5H!~H&?Q5H!s/$@Q5G!s/$AQ5F!s/$BQ5E!~Q$CQ5D!~Q0dQ5>!~Q1>!t:$!~Q4!~S,>!~S0?f0f:!~S:Zf>!zZ0[!s62\!s62]!s62^!s62_!s62`!s62a!s62b!s62cf!v|=!u,0?!u,2!s61\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!u,6!~/3@!~/6Zf@!~/,Z!s+$!s?%FfJ!~/BIO1Q1Z!~/<Z!~/%I!t{,!~/%IO3S5J!s:-a!s:&K!s:-b!s:&L!s:-c!s:&M!s:-d!s:&N!s:-e!s:&O!s:-f!s:&P!s:-gQ!tk2h!s73i!s73j!s73k!s73l!s73m!s73n!s73o!s7&!x06S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5W!~;&JQ5W!s/$KQ5V!s/$LQ5U!s/$MQ5T!s/$NQ5S!s/$OQ5R!~M$PQ5Q!~M0fQ5I!~M1I!tV$!~M6!~Q/I!~Q0Af0f<!~Q:[!z+$!s6,\!s62]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!|:7!ts/A!ts2!s61]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!ts4!~,3B!~,6[fB!~,,[!s+$!s?%FfL!~,BKO1Q1[!~,<[!~,%X!ty,!~,%XO3S5Y!s:-a!s:&Z!s:-b!s:&[!s:-c!s:&\!s:-d!s:&]!s:-e!s:&^!s:-f!s:&_!s:-g!s:&`!s:-hQ!u#2i!s73j!s73k!s73l!s73m!s73n!s73o!s7&!x14S5aO2S5bO2S5cO2S5dO2S5eO2S5fO2S5gO2S5h!~3&YQ5h!s/$ZQ5g!s/$[Q5f!s/$\Q5e!s/$]Q5d!s/$^Q5c!s/$_Q5b!~<$`Q5a!~<0gQ5X!~<1X!td$!~<:!~>,X!~>0Cf0f>!~>:\!z=$!s6,]!s62^!s62_!s62`!s62a!s62b!s62c!s6%!|95!ta/C!ta2!s61^!s62_!s62`!s62a!s62b!s62c!s6%!ta2!}r3D!}r6\fD!}r,!$&4$!s?%FfN!}rBMO1Q1\!}r<\!}r%iO!zc/`Q5iO3S5j!s:-a!s:&k!s:-b!s:&l!s:-c!s:&m!s:-d!s:&n!s:-e!s:&o!s:-f!s:&p!s:-g!s:&q!s:-h!s:&r!s:-iQ!u;2j!s73k!s73l!s73m!s73n!s73o!s7&!x22S5sO2S5tO2S5uO2S5vO2S5wO2S5xO2S5yO2S5zO2S5{!}x&jQ5{!s/$kQ5z!s/$lQ5y!s/$mQ5x!s/$nQ5w!s/$oQ5v!s/$pQ5u!s/$qQ5t!~%$rQ5s!~%0hQ5i!~%1i!tr$!~%<!~',i!~'0Ef0f@!~':]!zN$!s6,^!s62_!s62`!s62a!s62b!s62c!s6%!|83!tO/E!tO2!s61_!s62`!s62a!s62b!s62c!s6%!tO0!}_3F!}_6]fF!}_,]!s+$!}?'P!}_BOO1Q1]!}_<]!}_%|!zM0`Q5|O3S5}!s:-a!s:&!#ij-b!s:%6!#ij-c!s:&!#ij-d!s:&2!s:-e!s:&!tF/f!s:&4!s:-g!s:&5!s:-h!s:&!#_o-i!s:&!#_o-jQ!uO2k!s73l!s73m!s73n!s73o!s7&!x30S68O2S69O2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6A!}e&}Q6A!s/$~Q6@Q4sQ60Q6?!s/$1Q6>!s/$2Q6=!s/$3Q6<!s/$4Q6;!s/$5Q6:!s/$6Q69Q4wQ67Q68!}n0iQ5|!}n1|O!}nB!}p,|!}p0Gf0fB!}p:^!z_$!s6,_!s62`!s62a!s62b!s62c!s6%@!}^:^fG!t=2!s61`!s62a!s62b!s62c!s6%@!}L=H!}L6^fH!}L,^!s+$!}+'R!}LBQO1Q1^!}L<^!}L$6B!z70`Q6BO3S6!#\9-a!s:&D!s:-b!s:&E!s:-c!s:&F!s:-d!s:&G!s:-e!s:&H!s:-f!s:&I!s:-g!s:&!#S\-h!s:&!#S\-i!s:&!#S\-j!s:&!#S\-kQ!uc2l!s73m!s73n!s73o!s7&!x4-S6NO2S6OO2S6PO2S6QO2S6RO2S6SO2S6TO2S6UO2S6VO2S6WO2S6X!}R%6CQ6X!s/$DQ6W!s/$EQ6V!s/$FQ6U!s/$GQ6T!s/$HQ6S!s/$IQ6R!s/$JQ6Q!s/$KQ6P!s/$LQ6O!}[$MQ6N!}[0jQ6B!}[06B!}[E!}]+6B!}]0If0fD!}]:_!zp$!s6,`!s62a!s62b!s62c!s6%@!}K8_fI!t'2!s61a!s62b!s62cf!#W;0!}93J!}96_fJ!}9,_!}90T!}9BSO1Q1_!}9<_!}9%Y!}93YO3S6!#Px-a!s:&!#Px-b!s:&!#Px-c!s:&!#Px-d!s:&!#Px-e!s:&!#Px-f!s:&!#Px-g!s:&a!s:-h!s:&b!s:-i!s:&c!s:-j!s:&d!s:-k!s:&e!s:-lQ!uw2m!s73n!s73o!s7&!x5+S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6q!}?&ZQ6q!s/$[Q6p!s/$\Q6o!s/$]Q6n!s/$^Q6m!s/$_Q6l!s/$`Q6k!s/$aQ6j!s/$bQ6i!s/$cQ6h!s/$dQ6g!}H$eQ6f!}H0kQ6Y!}H1Y!}HG!}J,Y!}J0Kf0fF!}J:`!{%$!s6,a!s62b!s62c!s6%@!}86`fK!sq2!s61b!s62c!s6%@!|~9L!|~6`fL!|~,`!|~0V!|~BUO1Q1`!|~<`!|~%r!|~3rO3S6s!s:-a!s:&t!s:-b!s:&!$HK-c!s:&v!s:-d!s:&w!s:-e!s:&x!s:-f!s:&!$=A-g!s:&!$=A-h!s:&{!s:-i!s:&|!s:-j!s:&!#Gw-k!s:&!#Gw-l!s:%7!#Gw-mQ!v32n!s73o!s7&!x6&S71O2S7!s0$3O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7!#}>%6sQ7!#EM$tQ7!#EM$uQ7!#EM$vQ7!#EM$wQ79!s/$xQ78!s/$yQ77!s/$zQ76!s/${Q75!s/$|Q74!s/$}Q7!xs$6~Q72Q4wQ70Q71!}50lQ6r!}51r!}5I!}7,r!}70Mf0fH!}7:a!{:$!s6,b!s62c!s6%@!|}4afM!s_2!s61c!s6%@!|k7N!|k6afN!|k,a!|k0X!|kBWO1Q1a!|k<a!|k$7!#x'0`Q7>O3S7!#{10!s:%!#{10!s:%!#{10!s:%!#{10!s:%!#{10!s:%!#Ev-f!s:&!#Ev-g!s:&!#Ev-h!s:&!#Ev-i!s:&!#Ev-j!s:&!#Ev-k!s:&!#Ev-l!s:&!#Ev-m!s:&!#Ev-nQ!vG2o!s7&!x7$S7MO2S7NO2S7OO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7Z!|q%7?Q7Z!s/$@Q7Y!s/$AQ7X!s/$BQ7W!s/$CQ7V!s/$DQ7U!s/$EQ7T!s/$FQ7S!s/$GQ7R!s/$HQ7Q!s/$IQ7P!s/$JQ7O!s/$KQ7N!|z$LQ7M!|z0mQ7!#|`07>!|zK!||+7!#|r0Of0fJ!||:b!{K$!s6,c!s6%@!|j2bfO!sM2O!sM&!|X3P!|X6bfP!|X,b!|X0Z!|XBYO1Q1b!|X<b!|X%[!|X3[O3S7!#Cu-a!s:&!#Cu-b!s:&!#Cu-c!s:&!#Cu-d!s:&!#Cu-e!s:&!#Cu-f!s:&!#Cu-g!s:&!#Cu-h!s:&!#Cu-i!s:&!#Cu-j!s:&f!s:-k!s:&g!s:-l!s:&h!s:-m!s:&i!s:-n!s:&!#fo-o!s:$!x8$S7kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7y!|^&\Q7y!s/$]Q7x!s/$^Q7w!s/$_Q7v!s/$`Q7u!s/$aQ7t!s/$bQ7s!s/$cQ7r!s/$dQ7q!s/$eQ7p!s/$fQ7o!s/$gQ7n!s/$hQ7m!s/$iQ7l!|g$jQ7k!|g0nQ7[!|g1[!|gM!|i,[!|i0Qf0fL!|i:c!{\$!|2$!s;/Q!s;$!|E3R!|E6cfR!|E,c!|E0\!|EB[O1Q1c!|E<c!|E%z!|E3zO3S7!#At-a!s:&!#At-b!s:&!#At-c!s:&!#At-d!s:%8!#At-e!s:&!#bm-f!s:&!#bm-g!s:&!tn/h!s:&!#bm-i!s:&!#bm-j!s:&!#bm-k!s:&!#bm-l!s:&!$C^-m!s:&!$C^-n!s:&:!s:-o!s:&;!|H%8<O2S8=O2S8>O2S8?O2S8!s?$AO2S8BO2S8CO2S8DO2S8EO2S8FO2S8GO2S8HO2S8IO2S8J!|H&{Q8J!s/$|Q8I!s/$}Q8H!s/$~Q8GQ4sQ80Q8F!s/$1Q8E!s/$2Q8D!s/$3Q8C!s/$4Q8B!s/$5Q8A!s/$6Q8@!s/$7Q8?!s/$8Q8>!s/$9Q8=!s/$:Q8<Q4wQ!uS$!|Q0oQ7z!|Q1z!|QO!|S,z!|S0Sf0fN!|S1@!|16T!|1-n!&5$$100i2D4Hin!&0C$Df0O1!&5F'10211000!s'$!sFP1!sF~!sF~!sF~!sF~!sFI!x|&4^Q4]O3ef=Q1wf=f5f0O3O6!sd$!#5\$D!&$3$n21!&;<+!s/&!sF$4!s+$6!sL'!t:&!sL$128000i2E1E!{8$Ei2F2H!%%2$Fi2G3Hr!s3%GO2i2H4Hni!&;s$Hi2I3Hr!t/%I!s+$0g00`g!&=d$ei2J2H!za%Ji2K5regs'!s5$Ki2L4regs!s4$Lo").
Qed.

Lemma segs_wr_of_forallb : forall segs,
  forallb (fun seg => negb (seg_writable seg) || seg_readable seg)%bool segs = true -> APSX.segs_wr_ok segs.
Proof.
  intros segs H seg Hin Hw. pose proof (proj1 (forallb_forall _ _) H seg Hin) as Hs. cbn beta in Hs.
  rewrite Hw in Hs. exact Hs.
Qed.

Lemma asan_segs_wr : APSX.segs_wr_ok ASEGS.
Proof. apply segs_wr_of_forallb. vm_compute. reflexivity. Qed.

Section Derive.
Variable SEGS : list Segment.

Lemma fill_spec_of_imemset : forall (entryw : word) (entry : Z),
  Z_to_bv 64 entry = entryw ->
  (forall mem0 (s c : word) n rom regs (ret : word),
    (0 <= n)%Z -> (bv_unsigned s + n < 2 ^ 64)%Z ->
    store_ok SEGS mem0 s (Z.to_nat n) = true ->
    (align15 n s = 0%Z -> n <> 0%Z -> (bv_unsigned c < 256)%Z) ->
    ret_ok ret -> getr regs 1%bv = ret ->
    getr regs 10%bv = s -> getr regs 11%bv = c -> getr regs 12%bv = Z_to_bv 64 n ->
    exists regs',
      msteps SEGS (mkst regs entryw mem0 rom)
                  (mkst regs' ret (wbytes mem0 s (repeat (Z_to_bv 8 (bv_unsigned c)) (Z.to_nat n))) rom)
      /\ regs_agree (fun r => In r imemset_clob) regs regs') ->
  APSX.fill_spec SEGS entry 256.
Proof.
  intros entryw entry He SUM mem0 s c n regs ret Hn Hnw Hst Hc Hret R1 R10 R11 R12.
  destruct (SUM mem0 s c n (seg_rom SEGS) regs ret Hn Hnw Hst ltac:(intros; exact Hc) Hret R1 R10 R11 R12) as (regs' & Hms & Hag).
  exists regs'. rewrite He. split; [exact Hms|]. split.
  - eapply kept_ok_of_regs_agree; [apply imemset_clob_sub | exact Hag].
  - rewrite <- R10. apply Hag. unfold imemset_clob. cbn. intros [H|[H|[H|[]]]]; discriminate.
Qed.

Lemma fill_spec_of_memset : forall (entry : Z),
  (forall mem0 (d cv ret : word) (n : Z) rom,
    (0 <= n)%Z -> (bv_unsigned d + n < 2 ^ 64)%Z ->
    store_ok SEGS mem0 d (Z.to_nat n) = true -> ret_ok ret ->
    forall regs, getr regs 10%bv = d -> getr regs 11%bv = cv -> getr regs 12%bv = Z_to_bv 64 n -> getr regs 1%bv = ret ->
    exists regs',
      msteps SEGS (mkst regs (Z_to_bv 64 entry) mem0 rom)
                  (mkst regs' ret (wbytes mem0 d (repeat (cbyte cv) (Z.to_nat n))) rom)
      /\ getr regs' 10%bv = d /\ ms_agree regs regs') ->
  APSX.fill_spec SEGS entry AX2.two64.
Proof.
  intros entry SUM mem0 s c n regs ret Hn Hnw Hst Hc Hret R1 R10 R11 R12.
  destruct (SUM mem0 s c ret n (seg_rom SEGS) Hn Hnw Hst Hret regs R10 R11 R12 R1) as (regs' & Hms & H10 & Hag).
  exists regs'. split; [exact Hms|]. split; [|exact H10].
  eapply kept_ok_of_regs_agree; [apply ms_clob_sub | exact Hag].
Qed.

Lemma copy_spec_of_imemcpy : forall (entryw : word) (entry : Z),
  Z_to_bv 64 entry = entryw ->
  (forall mem0 (dst src : word) n bs rom regs (ret : word),
    cpyH SEGS mem0 dst src n bs ->
    ret_ok ret -> getr regs 1%bv = ret ->
    getr regs 10%bv = dst -> getr regs 11%bv = src -> getr regs 12%bv = Z_to_bv 64 n ->
    exists regs',
      msteps SEGS (mkst regs entryw mem0 rom) (mkst regs' ret (wbytes mem0 dst bs) rom)
      /\ regs_agree (fun r => In r imemcpy_clob) regs regs') ->
  APSX.copy_spec SEGS entry.
Proof.
  intros entryw entry He SUM mem0 dst src n bs regs ret Hn Hlen Hrd Hst Hdisj Hnws Hnwd Hret R1 R10 R11 R12.
  destruct (SUM mem0 dst src n bs (seg_rom SEGS) regs ret ltac:(constructor; assumption) Hret R1 R10 R11 R12) as (regs' & Hms & Hag).
  exists regs'. rewrite He. split; [exact Hms|]. split.
  - eapply kept_ok_of_regs_agree; [apply imemcpy_clob_sub | exact Hag].
  - rewrite <- R10. apply Hag. unfold imemcpy_clob. cbn. intros [H|[H|[H|[H|[]]]]]; discriminate.
Qed.

Lemma miz_spec_of_summary : forall (entryw : word) (entry : Z),
  Z_to_bv 64 entry = entryw ->
  (forall mem (beg sp : word) N rom regs (ret : word),
    (0 <= N <= 2 ^ 40)%Z ->
    (bv_unsigned beg + N + 8 <= 2 ^ 64)%Z ->
    (16 <= bv_unsigned sp)%Z ->
    store_ok SEGS mem (Z_to_bv 64 (bv_unsigned sp - 8)) 8 = true ->
    (bv_unsigned beg + N <= bv_unsigned sp - 8 \/ bv_unsigned sp <= bv_unsigned beg)%Z ->
    (forall a : word, (bv_unsigned beg <= bv_unsigned a < bv_unsigned beg + N)%Z ->
       rdn SEGS mem a 1 = Some [Z_to_bv 8 0]) ->
    ret_ok ret -> getr regs 1%bv = ret -> getr regs 2%bv = sp ->
    getr regs 10%bv = beg -> getr regs 11%bv = Z_to_bv 64 N ->
    exists regs',
      msteps SEGS (mkst regs entryw mem rom)
                  (mkst regs' ret (wbytes mem (Z_to_bv 64 (bv_unsigned sp - 8)) (word_to_le_bytes 8 ret)) rom)
      /\ regs_agree (fun r => In r memisz_clob) regs regs'
      /\ getr regs' 10%bv = Z_to_bv 64 1 /\ getr regs' 2%bv = sp /\ getr regs' 1%bv = ret) ->
  APSX.miz_spec SEGS entry.
Proof.
  intros entryw entry He SUM mem beg sp N regs ret HN Hnw Hsp Hst Hdisj Hz Hret R1 R2 R10 R11.
  destruct (SUM mem beg sp N (seg_rom SEGS) regs ret HN Hnw Hsp Hst Hdisj Hz Hret R1 R2 R10 R11) as (regs' & Hms & Hag & H10 & _ & _).
  exists regs'. rewrite He. split; [exact Hms|]. split; [|exact H10].
  eapply kept_ok_of_regs_agree; [apply memisz_clob_sub | exact Hag].
Qed.
End Derive.

Lemma asan_fill_spec_imemset : APSX.fill_spec ASEGS (AP.x_imemset ASAN_B) 256.
Proof.
  apply (fill_spec_of_imemset _ asan_imemset_entry); [apply bv_eq; reflexivity|].
  exact asan_imemset.
Qed.

Lemma asan_fill_spec_memset : APSX.fill_spec ASEGS (AP.x_memset ASAN_B) AX2.two64.
Proof.
  apply fill_spec_of_memset. intros mem0 d cv ret n rom Hn Hnw Hst Hret regs R10 R11 R12 R1.
  exact (AsanMemsetB.memset_summary mem0 d cv ret n rom Hn Hnw Hst Hret regs R10 R11 R12 R1).
Qed.

Lemma asan_copy_spec_imemcpy : APSX.copy_spec ASEGS (AP.x_imemcpy ASAN_B).
Proof.
  apply (copy_spec_of_imemcpy _ asan_imemcpy_entry); [apply bv_eq; reflexivity|].
  exact asan_imemcpy.
Qed.

Lemma asan_copy_spec_memcpy : APSX.copy_spec ASEGS (AP.x_memcpy ASAN_B).
Proof.
  intros mem0 dst src n bs regs ret Hn Hlen Hrd Hst Hdisj Hnws Hnwd Hret R1 R10 R11 R12.
  pose proof (u64_range dst) as Hdr.
  assert (HOK : AsanMemcpyBaseB.mcH mem0 dst src n bs) by (constructor; try assumption; lia).
  destruct (AsanMemcpyB.ref_memcpy mem0 dst src n bs (seg_rom ASEGS) HOK regs ret Hret R1 R10 R11 R12) as (regs' & Hms & Hk).
  exists regs'. split; [replace (Z_to_bv 64 (AP.x_memcpy ASAN_B)) with (0xc1ad8%bv : word) by (apply bv_eq; reflexivity); exact Hms|].
  split; [apply kept_ok_of_keeps; exact Hk|].
  rewrite <- R10. apply Hk. unfold callee_kept. in_list.
Qed.

Lemma asan_miz_spec : APSX.miz_spec ASEGS (AP.x_memiszero ASAN_B).
Proof.
  apply (miz_spec_of_summary _ asan_mem_is_zero_entry); [apply bv_eq; reflexivity|].
  exact asan_mem_is_zero.
Qed.

