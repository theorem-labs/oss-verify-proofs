(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_freeC.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 1 of its 156 lines of code is new or changed and 169 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc R_quar_defs R_qput R_qenqueue R_qenqueue_N R_qenqueue_F RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate RT_freeA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeC () := KReplay.lz_vm "##`GC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B7RT_fkit7fk_slotK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!sK,4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!vA$00I!srA0K!sr56VarMap1!t8$!v5>0I!sb?!t$75Tauto8GFormula05!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!x{?!uO$1!v6<8B!t\&C!yE@CZ!sT$Checker_sound!tB25Logic2eq!y#/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!z7<4fi!u5/!zt6!tQ93and00C5!s~&6!|R%6BinInt1Z2le!#4-p;R_prim_defs2rb!t'q8RT_state4l_SB!t&z3lay!t%z6p_abeg!wT<3add!tIpA;R_sizeclass9ClassSize!tO=mul!sC<6of_natC!{p;6lengthI!xazckst00!yg{r_st!t&z2pr!t$z7r_muse!t,{8kUserCap!#3E=!vS{5l_PR!~Aviface8SEGTOP_A!t-q6Layout@K_HIGH_SHADOW_hi!xl{l_ACEIL!~+=pow!#5{{_T!#4Xp6Shadow3SHB!uG34Znat5Nat2Z9is_nonneg!#G]x6fk_p!#:Ur7RT_geo07g_grant!#?l8or!#?l>prod!#?l>!sF$!#Aj+5Lists4List2In!#HFA2!}z~AB!t'}TCX!t'}DTV!t'}FS!v5~DN!t'~S!u0|>startup!|2%s!#:rz!t+$_ok!#@u<moduloI!}[;0!#9'w?K_LOW!#9&&lo!#55x8fk_aceil!#41;2K!#Jd;1!vQ<>pow_po!#7A&!vY84True!#KP=:pow!sf9!#4]+:comparison!sp>7!sL%e!#UX?2!#RvE8!#R$H5!#RrD2!#7$;6option!t^H6!t7E3!uk@3!sgE7!#Pr=N!tt8!sg2!v+7!#Zc:2!w#D5Psatz!up8!sO8!w/=3nat!sEC1!u2N1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition W_E (T b0 bB usp : Z) : list ivl :=
  [(T + 80, T + 112); (T + 2128, T + 2132); (T + 2784, T + 2792); (b0, b0 + 8192); (bB, bB + 8192); (usp - 2400, usp)].
Definition TZ_E (T : Z) : list ivl := [(T + 80, T + 112); (T + 2128, T + 2132); (T + 2784, T + 2792)].

Section SegE.
Variables (Σ : rtsA) (j0 jB : nat) (st0 stB : ckst) (usp : Z).
Hypothesis HG : geo_ok Σ.
Hypothesis Hj0 : nth_error (r_st (pr Σ 24)) j0 = Some st0.
Hypothesis HjB : nth_error (r_st (pr Σ 24)) jB = Some stB.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation b0 := (p_abeg (l_SB (lay Σ)) 24 j0).
#[local] Notation bB := (p_abeg (l_SB (lay Σ)) 24 jB).
#[local] Notation W := (W_E (l_T (lay Σ)) (p_abeg (l_SB (lay Σ)) 24 j0) (p_abeg (l_SB (lay Σ)) 24 jB) usp).
#[local] Notation D := [(24, j0); (24, jB)].
#[local] Notation TZ := (TZ_E (l_T (lay Σ))).

Lemma se_geo :
  0 < PRB /\ SEGTOP_A <= PRB /\ K_HIGH_SHADOW_hi <= PRB /\ PRB + 0x2000011000 <= l_ACEIL L /\ PRB <= SB /\ SB + 2 ^ 37 + 4096 <= PRB + 0x2000011000
  /\ rb SB 24 <= b0 /\ b0 + 8192 <= rb SB 24 + kUserCap /\ rb SB 24 <= bB /\ bB + 8192 <= rb SB 24 + kUserCap
  /\ rb SB 24 + kUserCap <= SB + 2 ^ 37 /\ 0 <= rb SB 24
  /\ 0 < T /\ T + 4096 <= l_ACEIL L /\ 2 ^ 44 + SHB <= l_ACEIL L /\ l_ACEIL L <= 2 ^ 47.
Proof using HG Hj0 HjB.
  ltac2:(KReplay.run1z (kr_t_RT_freeC ()) [] "#$`Jp%1p%2p%3p%4p'2g0000S10p,2Σp,2HGg001NS11g001lS12Q!s%$g002QS13g0036S14O1O1S15!s,%6O1S17p,2j0p,3st0g003[S18g004;S19O1g004gS1:Q!s3&5GS1;g005eS1<!s8$6CS1=Q!s3'aS1>g007ES1?!s;'80S1@g008OS1AQ1Ag008oS1Bg009OS1CQ!sQ&Q1@Q!sG$Q!sB$:3S1DQ1<g00:^S1EQ1<Q11Q!u:$2g00;AS1FQ!s>&7O2S1GO4g00;hS1HO7Q!t#9Q!sz$Q1GQ!sc,1Q13!s%-!vC&I!s,%JO1S1KO2O4Q1HO7O7g00<H!t%,BO2S1Lg00<jf0f2g00=\S1Mg00>6S1Ng00>VS1O!u%$?6S1PQ!s;$?Pf0f2O2Q1OO3dg00@<!ub%@[S1Qf1O3O4S1Ri204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00A9S1Sg00ATS1T!vO'!v?$Q1TQ17Q!uC$2f0i237__arith!sc$3S1Up,3Hj0O7Q1SQ1Tg00B0g00CMg00DiS1V!z,$!v6%W!w;&Xg00FDS1YQ!s9$!yd$O3S1ZO2S1[!so+GbS1\Q1Zg00H?Q17O1S1]O2Q1\Q!si$IcS1^Q1]g00J@g00J`g00K@g00L^g00N:!tI$!tB&_O1O2S1`O1S1aO2S1bO2S1cO2S1d!t@$S!ub$bg00OTQ1_O1S1e!uw&eg00Q3S1fO2O2S1gQ!vD&2!s%1!xs&hO1!s/%iO1S1jQ1]O2S1kO2S1lO2S1mO2!t<$[Q1mQ!w>$RSS1nQ1Qg00RoQ!vQ0oO2S1p!v1+TLS1qQ!s<%r!s<+UlS1s!s<&t!u@'\Q1o!tt7!s%83!s2:!s%Gi!uf%!s$'S1uO1S1v!s4'w!s?,x!sP1!s$9S1yO2S1zg00WR!v'1{O2S1|!uW'oQ1WO2S1}!uh-\Q1Wg00Y1S1~!us'!w]%20!}k'!uY%!wl'2!s'$2O2S23O2S24!sM$uO1S25O2Q1zO2S26!ww'!t7+Z!sM$vO1S27O2S28!zT%Q1fO2S29!xQ&T!s9$!{M-BO3S2:O2S2;!ss,2:Q!sk%<Q!s`-29Q24!sn,QQ1X!s4&!yA&YN!v<02=O2S2>!s}-=Q25O2S2?Q!vX$2@!u6-~Q!v/&!xb+3!vK/AO1S2B!s2%CO1S2DO2S2Eg00ZiS2FO2!sy&G!sv${!sv-!sp$!sa'HO1S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2!s$9S2Of0!|/+Q1dQ1lQ!s:%!s1$1SQ1gQ1k!s:&!s1$!#:v-!w3'p,3stBg00\BQ!~X$2P!vj'aO2S2QQ1Ui244cstrpB2124p,3HjB!#4{$!wi2!#4%$cO2S2RQ!~$$2S!wW%2;Q2S!tZ%!s1%1SQ!sJ$!s:&R!u&:g00\g!u+,!xL&!~K%!{L%!~A%}Q26O2S2TO2S2UO2S2V!sR+2V!sw&!s1$!s`%2U!s:&!s1$!sn%2T!s:&!s1$!s|'!s:&}Q26g00^DS2W!vd/oQ1yg00_bS2XQ1Pg00`<Q1<Q1<O2S2Yg00`\S2Z!s9%!sU%O4S2[Q2[O3g00a<S2\Q2YQ2[g00aSS2]!s4$!sX&g00b3!{&/!#4]0!#34'S2^O4S2_Q!se1!{G&4S2`Q!t#4cP!t#4wO1S2aO4!sS5dm!sS025!sK7fJ!ty=!s%>3!s/32CO1!s$H!tR6gg!tR4x!sP9iD!uI1^O4Q18Q2YO1O3!s$'S2bO3S2cO3S2dO3Q1M!ws%O2O3Q!x$-ja!#3p0eO3eO5g00lGS2f!sB,!xq&3!{--P!t]%mgS2gQ1oQ!#6S$QO3S2h!{O+g00nGS2i!|{$zg00naS2jO2Q1tO2S2kQ!sA'Q2aO2Q1rO2S2!}8$mO2S2nO2S2o!{n,o!}7$hQ2n!}7&!s1$!|&&m!|&,m!sN$kQ2!}_'kQ2lg010F!}K02L!sN$GQ2K!sN&!s1%!|9/!zI$g011eS2pQ1P!vY%Q2`!vg,`Q!w&$!sE,_!sE3cO3Q!|w$!s7'!sE1b!wh,`O2!x0%!sE-!w[%Q!wV0!|0%!wV$!#8h%P!|G$g!#8k&!wQ&q!sH$@!s+$!w1$2?Q!wG%TQ1sQ2=O2O2!sA-a!sA&q!sA&O2S2!w[$sO2S2t!vE&>Q2t!sy$qQ2s!s:&!s1$!t;%2r!s:&@Q2rg012?S2u!yN'T!|oO3!|u16O1!s$GS2v!#Aj$2w!tAR!tJ5!s%Jv!tdE!s$AS2x!u&&y!|L+Q!#A8$!#@3%!#=u$WQ1^Q17!#=-&jO2S2zO2S2{O2S2|Q1ZO2S2!#Ap&!#@L$2|!uwU!s%MI!uSE!s$=S2~O2S30O2S31!u''|Q2:O2S3!#Ag'<Q!sH%!#4-$TQ30Q24O2S34!v8'QQ2|O2S35Q2NO2S36O2S37O2S38O2S39O2S3!sz$;O2S3<O2S3=O2S3>O2S3?O2Q2PQ2Qg012ZS3@Q20Q22O2S3A!#Bs$Q2!tN$B!t:'2O2!s?'3O2pB1000S3C!s/'D!sN'!s\$Eg013BS3Fg013^S3G!t,%f1O3pB0000i252HapB0125S3HQ3EQ3F!si'!t-+pB1!sF$IQ!to&IO2S3JQ!td,I!td,J!td,K!s/'L!t#&!tO&I!tO,!tI'M!tI1J!tI3N!tI'DO2S3O!tI-D!tI,E!tI,P!s/'Q!tI1D!tI5R!tI1E!tI3S!tI&!{X$3T!tI,1j!tI,z!tI,U!s/'V!tI01j!tI5W!tI1z!tI3Xf1Q1Mg014Bg014h!xH'O2Q3BeS3YO1S3ZQ3Uf4Q!s3%[Q3Pf7!s3&\Q3Kf:!s3&]Q3CQ1<Q18Q19O1Q!#YC'15IS3^Q1<f1O2S3_Q!#Y>'15gS3`!#We8!#W|?!#Wv$QO2S3ag016Kg0172S3b!s>$!|N$c!#Wo%S3dg017US3eQ1AO1Q3dO8Q1LQ1R!#Vk$!#V_$!#VV$i264__x1!v^$6S3f!sv$nQ1Qf0!wR'!u<%g!vg-6S3hf0Q1ofnO2!#Vb$i277__sat1!s7%7i28!s7&!t?%8i296!s7$8!s6$9i2:!s6%6!s6$:i2;!s6%5!s6$;!s<'<!s<%7!s6$<!sb'=!s<%9!s6$=!t0'>!tA&!uT%>!tX%!s+$4Q2uQ2wQ3?!~}%Q3AQ3DQ3HQ3IQ3JQ3LQ3MQ3NQ3OQ3QQ3RQ3SQ3TQ3VQ3WQ3XQ!y+$Q!x}$Q!xv$Q!xo;Q!x`,Q!x[]2vO2S3iQ1FQ!xI-jQ!xD+j!xD=!x<%!sr$TQ2v!x9%!s0$1!{w06!x3%f!x3'!vN-!wk&!wK%!s+$;!s2-<!sD-=!sV-!w85yQ3>!w8~!w8Kg0187!wQTg018[S3kQ1<Q3c!}<'yO2S3lO3S3m!#bJ0!#<PF!#?L'!#@#CJ!#<`D!s$7S3n!#cZ'!y~HxO2!y{2oO7!y},!{#93d!sH,oO8!zIG!#J=%\f0!va&pQ3n!zW&xf!#7&%g!s5&2!zf-!zl2QfnO!zh%!znv1|Q3=!znv!#8t69>S3q!yq$^Q1<f2O2S3rf1Q1;!w6$O4S3s!#3O_!z^%!#8r%!#[}%2S3t!xW+u!x3,u!x1Ci2?4__x!s4%?!uK'TQ3pf1!#K/%\f1!xI&v!x/0126!s+$?f0Q1{Q1ofj!x0~}Q3<!x0~!x0+Q!wdcc!wd$!wT,w!wT,w!wTC!wL2f0!wK&f1!w@=WQ1ofb!w@}26Q3;!w@~!w@mk!s+-cg019\S3xQ!#5i+0O2S3yg01:?S3zQ21!#Z-$S3{!sH'5O2S3|O3!x1$!so%tQ3lO3!x<+}!x<,}!x<R!#jC$f0Q23O2S3~!#U[$3v!|u'!|x%23O2!#Uu%\f2!}/$!xh;oQ1Wfa!xh~}Q3:!xh7!xP/!xt;Z!xb$[!xb$\!xt$!xh~!xh%cg01:]S40!t1$GQ!xk%3yQ3z!#p8$3O3S41O3S42!}[143!xE+43!xEIS44!xH/f0Q2{O2S45!#66/2{O2!}q9S46f0Q1ZQ1Wp+01I!x5}31Q39!x5y!#g1$]Q19g01;@S47g01;lS48!#BE$<US49!s1%=>S4:Q!s%$g01=]S4;O1O1S4<O1O2Q!sX$Q!sS$Q4<!s73:Q!sT$2!s6';!#_j$S4=O3g01><S4>O2!ym'O3S4?!yr,!#<{$!#=%,4O2S4@f2!#=%+f1!sA&3O2S4AO4!zMD>!zdU!zV&!#3p$7O2S4B!#=\&!$$T%2O3S4C!#=t,hO2S4D!#C}G4D!#F4+2~O2S4E!$%9'!#C}B!|kHQ4BO3S4F!#5r,!#5x&!|b%GQ4C!#6$'!tA+!u'A!st-4GQ4E!#6h+4H!#EVD!}@%i2@4__x3!s4$@i2A4__x4!s4$AQ!zg/!#\w%^Q27f2O2f3!#<J$3!vN$!}k/7O!$$w$\f2!~4&I!s]&3!#eH$!sQ&2!sQ/3!sQ$!sr&!#Fd4!~T%!s+$@!s+$AS4Jf0Q1eQ1aQ1WQ1Zfsp+01EO!#S@$!~hw2Q38!~hr44Q46f0Q2:Q1Wf{!#4u}3Q37!#4u}!#3994A!#3/2!s=%@f4!s=,!#37~4BQ4DO3S4K!~w,2AO2S4L!~wILQ1FQ!~lk!}h3K!~P5!}pM!}h%!}`&!{t12:fsfw!{q~4Q36!ydv!#Wh<!#6cE42Q4E!#ET%{!xK+!#[SE1\Q45Q2~O2Q3~O2!#S^+WO!sU%!v`w5Q2N!}Fx2]Q19Q47Q4=Q!#=n0!}X8!}<&f2Q3r!}X$!}M+!#E'`!#<q$5O2S4M!#YA/!#<=`i!}E$M!#;nO3a!s[$!$?{'8!#PWR1!#ac,!#:^&QQ4I!#:H<!#K#'bffO4!t&$!#K%v>Q2M!#Pkq3fQ3hf0Q2=fG!#d1}@Q2L!#Ru~!#RuqcQ!#R7'!#Le+N!#7[+N!#R+Tf0Q25O2!#L_05!#L_:!#[l$2=f?!#Qh}!$+L$!w[5!wO/!wg/!w[8!#4B$P!w[~!w['!#QW,2CO1O3Q3c!wk4O!wk,O!#VqU2Ef0!wk/Q2Ef1!wkBFfL!wk{!#q\~!#q\e!#`M%!w_/HO1!#K],P!wT,P!#qaHf0Q2J!#`U%!#}H26!w7$fK!#4VxO!s$@Q2Oei2B3_H!#|V$Bi2C3GT!#M^$C!#9%$n201100001012!s/$00i2D1H!sK$Di2E2_!s2%E!sW=!sR'F3GT!#z1$F!sS?2!sS$G2X!vd%Gi2H2X!s^%H!s^+0!s^;I3_H!s_%Ii2J3PG!#Op$J!s`'1!tm<K3_H!t5%K!sSC!vN%!uhC!v6E!u%%L2P!ts%Li2M2P!wG%M!vnEN2P!u`%N!sREO2P!uR%O!v#EP2P!s2%P!u2C!uX%i2Q2B!u+%Q!t++0!t+;R2B!u+%R!tXES2B!u+%S!tXKT2A!tX%T!tXEU2A!tX%U!tXEV2A!tX%V!tXCo").
Qed.

Lemma se_disj :
  (T + 4096 <= 0x10000 \/ SEGTOP_A <= T) /\ (T + 4096 <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= T)
  /\ (T + 4096 <= PRB \/ PRB + 0x2000011000 <= T).
Proof using HG.
  clear - HG.
  pose proof (g_grant Σ HG T 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (_ & _ & _ & GT4 & GT5).
  pose proof (g_apart Σ HG 0 2 _ _ ltac:(lia) eq_refl eq_refl) as A02. cbn [fst snd] in *. unfold apart in *.
  split; [exact GT5|]. split; [exact GT4|]. lia.
Qed.

Ltac geo := pose proof se_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16);
  pose proof se_disj as (T5 & T4 & ATP).
Ltac dj := unfold fa, RIS_of in *; unfold SEGTOP_A, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, rb, kUserCap, kFaCap, apart in *; lia.
Ltac w6 t1 t2 t3 t4 t5 t6 := unfold W_E; cbn [disjoint_from];
  split; [t1|]; split; [t2|]; split; [t3|]; split; [t4|]; split; [t5|]; split; [t6 | exact I].

Lemma se_apart : forall j j' g1 g2, j <> j' -> nth_error (startup_grants L) j = Some g1 -> nth_error (startup_grants L) j' = Some g2 ->
  apart (fst g1) (snd g1) (fst g2) (snd g2).
Proof using HG.
  clear - HG. intros j j' g1 g2 Hne H1 H2. destruct (Nat.lt_ge_cases j j') as [Hl|Hl]; [exact (g_apart Σ HG j j' g1 g2 Hl H1 H2)|].
  pose proof (g_apart Σ HG j' j g2 g1 ltac:(lia) H2 H1) as X. unfold apart in *. lia.
Qed.

Lemma se_img : forall a k, 0x10000 <= a -> a + k <= SEGTOP_A -> disjoint_from [] a k -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros a k H1 H2 _. geo.
  w6 ltac:(clear - H1 H2 T5; dj) ltac:(clear - H1 H2 T5; dj) ltac:(clear - H1 H2 T5; dj) ltac:(clear - K12 K11 K6 H2 K2 K5 K7; dj)
     ltac:(clear - K12 K11 K6 H2 K2 K5 K9; dj) ltac:(clear - H2 K15 Hsp; dj).
Qed.

Lemma se_Tz : forall a k, T <= a -> a + k <= T + 4096 -> disjoint_from TZ a k -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros a k H1 H2 HZ. geo. unfold TZ_E in HZ. cbn [disjoint_from] in HZ. destruct HZ as (Z1 & Z2 & Z3 & _).
  w6 ltac:(clear - Z1; dj) ltac:(clear - Z2; dj) ltac:(clear - Z3; dj) ltac:(clear - H1 H2 ATP K5 K6 K7 K8 K11 K12; dj)
     ltac:(clear - H1 H2 ATP K5 K6 K9 K10 K11 K12; dj) ltac:(clear - H2 K14 Hsp; dj).
Qed.

Lemma se_grant : forall j b gn a k, nth_error (startup_grants L) j = Some (b, gn) -> (j = 1 \/ j = 3 \/ j = 4 \/ j = 5)%nat ->
  b <= a -> a + k <= b + gn -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros j b gn a k Hj Hjr H1 H2. geo. pose proof (g_grant Σ HG b gn (nth_error_In _ _ Hj)) as (B1 & B2 & B3 & B4 & B5).
  assert (Hj2 : j <> 2%nat) by (clear - Hjr; lia). assert (Hj0' : j <> 0%nat) by (clear - Hjr; lia).
  pose proof (se_apart j 2 (b, gn) (T, 4096) Hj2 Hj eq_refl) as HT1. pose proof (se_apart j 0 (b, gn) (PRB, 0x2000011000) Hj0' Hj eq_refl) as HT2.
  cbn [fst snd] in HT1, HT2.
  w6 ltac:(clear - H1 H2 HT1; dj) ltac:(clear - H1 H2 HT1; dj) ltac:(clear - H1 H2 HT1; dj) ltac:(clear - K6 H1 H2 HT2 K5 K7 K8 K11 K12; dj)
     ltac:(clear - K6 H1 H2 HT2 K5 K9 K10 K11 K12; dj) ltac:(clear - H2 B3 Hsp; dj).
Qed.

Lemma se_ris : forall a k, RIS_of SB <= a -> a + k <= RIS_of SB + 4096 -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros a k H1 H2. geo.
  w6 ltac:(clear - H1 H2 ATP K5 K6; dj) ltac:(clear - H1 H2 ATP K5 K6; dj) ltac:(clear - H1 H2 ATP K5 K6; dj) ltac:(clear - H1 K8 K11; dj)
     ltac:(clear - H1 K10 K11; dj) ltac:(clear - H2 K4 K6 Hsp; dj).
Qed.

Lemma se_fa : forall c' a k, 1 <= c' <= 31 -> fa SB c' <= a -> a + k <= fa SB c' + kFaCap -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros c' a k Hc' H1 H2. geo.
  w6 ltac:(clear - Hc' H1 H2 ATP K5 K6; dj) ltac:(clear - Hc' H1 H2 ATP K5 K6; dj) ltac:(clear - Hc' H1 H2 ATP K5 K6; dj)
     ltac:(clear - K11 K6 K5 Hc' H1 H2 K7 K8 K12; dj) ltac:(clear - K11 K6 K5 Hc' H1 H2 K9 K10 K12; dj) ltac:(clear - Hc' H2 K4 K6 Hsp; dj).
Qed.

Lemma se_slot : forall c' i' st a k, 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i' = Some st -> ~ In (c', i') D ->
  p_abeg SB c' i' <= a -> a + k <= p_abeg SB c' i' + ClassSize c' -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros c' i' st a k Hc' Hn' HD H1 H2. geo.
  assert (Hne0 : c' <> 24 \/ i' <> j0) by (destruct (Z.eq_dec c' 24) as [->|X]; [right; intros ->; apply HD; left; reflexivity | left; exact X]).
  assert (HneB : c' <> 24 \/ i' <> jB) by (destruct (Z.eq_dec c' 24) as [->|X]; [right; intros ->; apply HD; right; left; reflexivity | left; exact X]).
  pose proof (g_slot_apart Σ HG 24 j0 c' i' _ _ ltac:(lia) Hc' Hj0 Hn' ltac:(destruct Hne0; [left; congruence | right; congruence])) as Y0.
  pose proof (g_slot_apart Σ HG 24 jB c' i' _ _ ltac:(lia) Hc' HjB Hn' ltac:(destruct HneB; [left; congruence | right; congruence])) as YB.
  change (ClassSize 24) with 8192 in Y0, YB.
  pose proof (fk_slot Σ HG c' i' _ Hc' Hn') as (Z1 & Z2 & Z3 & Z4).
  assert (Z5 : PRB <= p_abeg SB c' i' /\ p_abeg SB c' i' + ClassSize c' <= PRB + 0x2000011000) by (clear - Hc' Z1 Z2 Z3 K5 K6; unfold rb, kUserCap in *; lia). destruct Z5 as (Z5 & Z6).
  w6 ltac:(clear - H1 H2 ATP Z5 Z6; dj) ltac:(clear - H1 H2 ATP Z5 Z6; dj) ltac:(clear - H1 H2 ATP Z5 Z6; dj) ltac:(clear - H1 H2 Y0; dj)
     ltac:(clear - H1 H2 YB; dj) ltac:(clear - H2 K4 Z6 Hsp; dj).
Qed.

Lemma se_shad_slot : forall c' i' st a k, 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i' = Some st -> ~ In (c', i') D ->
  shad (p_abeg SB c' i') <= a -> a + k <= shad (p_abeg SB c' i' + ClassSize c') -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros c' i' st a k Hc' Hn' HD H1 H2. geo.
  pose proof (fk_slot Σ HG c' i' _ Hc' Hn') as (Z1 & Z2 & Z3 & Z4).
  pose proof (shad_lo (p_abeg SB c' i') ltac:(clear - Hc' Z1 K1 K5; unfold rb in *; lia)) as Q1.
  pose proof (shad_hi (p_abeg SB c' i' + ClassSize c') ltac:(clear - Hc' Z1 Z2 Z3 K4 K5 K6 K16; unfold rb, kUserCap in *; lia)) as Q2.
  w6 ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - K12 K11 K6 K5 H2 K3 K7 Q2; dj)
     ltac:(clear - K12 K11 K6 K5 H2 K3 K9 Q2; dj) ltac:(clear - H2 Q2 K15 Hsp; dj).
Qed.

Lemma se_shad_reg : forall c' a k, 1 <= c' <= 31 -> shad (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) <= a ->
  a + k <= shad (rb SB c' + 2 ^ 32) -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros c' a k Hc' H1 H2. geo.
  assert (Hau : 0 <= ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) by (clear - Hc'; apply Z.mul_nonneg_nonneg; pose proof (ClassSize_range c' Hc'); lia).
  pose proof (shad_lo (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) ltac:(clear - Hc' Hau K1 K5; unfold rb in *; lia)) as Q1.
  pose proof (shad_hi (rb SB c' + 2 ^ 32) ltac:(clear - Hc' K4 K5 K6 K16; unfold rb in *; lia)) as Q2.
  w6 ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - K12 K11 K6 K5 H2 K3 K7 Q2; dj)
     ltac:(clear - K12 K11 K6 K5 H2 K3 K9 Q2; dj) ltac:(clear - H2 Q2 K15 Hsp; dj).
Qed.

Lemma se_shad_app : forall lo hi a k, 0 <= lo -> hi <= 2 ^ 47 -> (hi <= PRB \/ PRB + 0x2000011000 <= lo) ->
  (forall k' s', nth_error (sec Σ) k' = Some s' -> In k' [] -> hi <= s_mb s' \/ s_mb s' + smsz (s_n s') <= lo) ->
  shad lo <= a -> a + k <= shad hi -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros lo hi a k H0 H47 Hoff _ H1 H2. geo.
  pose proof (shad_lo lo H0) as Q1. pose proof (shad_hi hi H47) as Q2.
  w6 ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - K12 K11 K6 K5 H2 K3 K7 Q2; dj)
     ltac:(clear - K12 K11 K6 K5 H2 K3 K9 Q2; dj) ltac:(clear - H2 Q2 K15 Hsp; dj).
Qed.

Lemma se_secmap : forall k s a k', nth_error (sec Σ) k = Some s -> ~ In k [] -> s_mb s <= a -> a + k' <= s_mb s + smsz (s_n s) ->
  disjoint_from W a k'.
Proof using HG Hj0 HjB Hsp.
  intros k s a k' Hk _ H1 H2. geo. pose proof (fk_map Σ HG k s Hk) as (Hn' & Y1 & Y3 & Y5 & Yp & _ & YG & _).
  pose proof (proj1 (Forall_forall _ _) YG (T, 4096) ltac:(unfold startup_grants; right; right; left; reflexivity)) as YT.
  cbn [fst snd] in *.
  w6 ltac:(clear - H1 H2 YT; dj) ltac:(clear - H1 H2 YT; dj) ltac:(clear - H1 H2 YT; dj) ltac:(clear - K6 H1 H2 Yp K5 K7 K8 K11 K12; dj)
     ltac:(clear - K6 H1 H2 Yp K5 K9 K10 K11 K12; dj) ltac:(clear - H2 Y3 Hsp; dj).
Qed.

Lemma se_stack : forall a k, usp <= a -> a + k <= USTACK_TOP -> disjoint_from W a k.
Proof using HG Hj0 HjB Hsp.
  intros a k H1 H2. geo.
  w6 ltac:(clear - H1 K14 Hsp; dj) ltac:(clear - H1 K14 Hsp; dj) ltac:(clear - H1 K14 Hsp; dj) ltac:(clear - H1 K4 K6 K8 K11 Hsp; dj)
     ltac:(clear - H1 K4 K6 K10 K11 Hsp; dj) ltac:(clear - H1; dj).
Qed.

End SegE.
