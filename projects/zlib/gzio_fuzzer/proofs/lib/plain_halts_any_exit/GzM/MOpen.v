(* SPDX-License-Identifier: MIT *)
(** MApiS.gzopen_s at GzSt's [gzops].  gz_open allocates the state, parses the mode ([mo_parse]: the
    mode, level, strategy and direct flag stay in range), allocates the path, opens the file ([mo_c_open]: musl's
    open at the flags gz_oflag gives, then fcntl for 'e'), moves to the file's end for 'a' ([mo_end_ap]) or reads
    the start offset for 'r' ([mo_start_rd]) (on the fresh fd of an empty file: offset 0, the entry as it was,
    [mo_lseek0]), and resets the handle ([MApi.gz_reset_m]), which then satisfies [h_ok] ([mo_fresh_ok],
    [mo_final]).  Every word gz_open opens with is one the nodes cover ([mo_word_ok]; "wx", O_WRONLY|O_CREAT|
    O_EXCL|O_TRUNC).
    zlib 1.4: mode 'G' (direct -1, reading only) and 'N' (O_NONBLOCK, which lps's open ignores on a
    regular file, so the words are unchanged); gz_open returns NULL for "rT", "wG" and "aG"; a read handle opens
    with direct 1 (auto-detect) or -1 ('G'); the fresh handle's junk and again start at 0 and gz_reset (1.4) sets
    junk -1 (reading), again 0 and skip 0 ([mo_rs]).  gzopen_m has six live branches: read -1 / 1, write 0 / 1,
    append 0 / 1. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzInst Require GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MOwn MHandle MDriver MFile MApi MApiS MLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_MOpen () := KReplay.lz_vm "#$]OI47Corelib4Init9Datatypes4list00!sF,7Numbers7BinNums1Z00C!sd;8list_indI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit2Gz5GzLib6gzmode00C!su_3GzM5MOpen6pm_okp!us25Logic2eq!um/!uO26option!tXb!uO+:parse_modeK!tAC1K!wrA1C!uE77f_equal!sC86eq_ind!t#B2!vF83and!vG4!va&or!v?k7pm!v<$!stc6GzDefs7GZ_NONE!sunREAD!suj8GZ_WRIT!tmk9GZ_APPENDC56Stdlib6ZArith6BinInt1Z2l!z7-!~A63!sD=8positive03!xZi8pm_level!t`@2!t`G1!sKG2!t6@1!uKi;pm_strategy!sxi9pm_direct!#6};4andb!xb<3leb!#8F<bool00K!~68eq!v5k<pm_set!x^%!tx=su!u=>eqb!wjnet!#7,H2!tBi>!tB&cloexec!u?qexcl!sxi?!sx&!{%k!#4H%:Z_FILTERE!#6:j>Z_HUFFMAN_ONLY!s|j5Z_RL!#8|kZ_FIX!uhe!w`%=!w`&!~i&!x\pnonblockK!#3+@1C4!}R&4Bool!s'$=andb_true_iff!}s<6leb_leK!#?@;1I!t&'9micromega:ZM!s1';!sv%!u`$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK4!sO67EnvRing3Pol01!spK2!w6<3nat!sEC1!u|N!sR76VarMap1t02I!sD?!w475Tauto8GFormula08I!uiC7!sQ'0C!su;5eKind!#:H<uni!t\?4kind!u`8!t|36!sJF4K!uHL1!y#>5PExpr!zDF3Op2!spG!#J4=!v>$1!v}<8B!u#&C!yN@CZ!sT$Checker_sound!sXA=!sX0C!yb<4find!v#I3!v#E4!x3F5!sJF3!#5KA2!|I@!|gA3!tNF:!{7B2!sjF!{[G!#O<85False!#O>94True!#DJ9!sB%!#Q:89!s{$!#Uec6GzInst4GzSt3GSt00I!#=/h4gzst!#Qha!tk/4gptr!v`,5Lists7ListDef6Forall00!#NR=t!#?Xi4zlen!uMl8wr_room!#HD`3GzM7MHandle4f!tno9rd_empty!tom7rd_offb!wVj6g_siz!#Wsj5s_ain!tintrm!stneek!xImWFILE_MAX!toc;GzContracts:err_resultC:!yHb!#b7$4Open5mo_rs!sxsg0!~skZ_OK!#d%9x!#d%=4prod0!tTk7set_msg!suoerr!suj8set_hav!}ak;Z_MEM_ERROR!|qkx!too3g_x!#4Ejg!xFd!#8r/h_ok!y<o!#62l!su$pos!#4Bn7open!uhm4g_fd!#Bs78!#lj$_r!#a^=t!#_d=pow!#U4=tb_lt!sF<>pow_pos_nonneg!sN<:pow!sJ&!#4E;:comparison!#B2=7!sL%e!#K5H5!#K5D7!#gc=N!#a[a!#;@/fd_range!#?jj:set_skip14!sxj9!|d$g!|fm8set_jun!~Uphow!|bkLOOK!tioeof!vXopastK!#3Ejzst01!stj3gzx!#WW>prod!#mwd!zT'GZBUFSIZE!u4j5gzbuf!v'l6gzstrm!svo_src!svl4gz_z!wTmset_rese!#8c<8eqb_refl!#>yk:h_ok_intro!#;I73notI!wDq!#GEj5s_src!#??n6src!#?>e!sy/8fresh_ok!#>d<add!v0j6in_off!v1pmsg!v1r6out!#CDl6g!$-{n6g_want!uepwr_api!#<GjGZIP!yb=mul!t7j<Z_DATA!#NNo;Z_BUF!sy%I!#7%n0!#7wo3!$'`8o!#m`4!s@,!#t#,!#cR8!#8tj5g!#C,m8g!#{bi!tk,!#C/l6x_nex!tio!#XJk3s_z!u\kb_data!u\mout!#5cl!#K$ng!#Loh!#6Z/e!#6Zg!sy/5gz!#=D?oppC5!#R5'!#R,%6PosDef3Pos3eqbK!#T7F2!#SGD!#SjE!#}-F7!yskx!#Zhf!x},star!zjnpast!tkm!$;|$!sui:g!$8'r7g!#JH%!v\lskip!stks_n!#44ms_a!stm4g_in!$C[;3snd!zOoth!#@#o!#^q`!#O]-5isinv!sul4z!#IGb!st/6h_file!#7|n7mode!#L6q7gz_use!yGnself!$J49x!#Dolb_ptr!#9PD3".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The mode string, the open flags                                           *)
(* ------------------------------------------------------------------------- *)

(** What gz_open's mode loop keeps: a mode it knows, a level of '0'..'9' or the default, one of the five
    strategies, direct -1 ('G', 1.4), 0 or 1 ('T'). *)
Definition pm_okp (p : gzmode) : Prop :=
  (pm_mode p = GZ_NONE \/ pm_mode p = GZ_READ \/ pm_mode p = GZ_WRITE \/ pm_mode p = GZ_APPEND)
  /\ -1 <= pm_level p <= 9 /\ 0 <= pm_strategy p <= 4 /\ (pm_direct p = -1 \/ pm_direct p = 0 \/ pm_direct p = 1).

Lemma mo_mode0 : pm_okp mode0.
Proof. unfold pm_okp, mode0, GZ_NONE, Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. cbn. lia. Qed.

Lemma mo_parse : forall m p pm, pm_okp p -> parse_mode m p = Some pm -> pm_okp pm.
Proof.
  ltac2:(KReplay.run1z (kr_t_MOpen ()) [] "#,W7p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000PS11O1g000nQ11Q10Q!s6&1PS12Q12g002_S13f!s=%3mS14g004GS15Q12!s;$4iS16f3f2O2g006:S17Q12f1O2S18O3Q13f2O1pB1000!s+%i202pmpB1120i211p!s1$1S19i221mpB0122Q!tO$Q!tJ%Q14Q!t@&Q16g006\S1:!t|$f2O2Q18O3g007<!sL,2!s1,5!sr%f0f0f4i231oi241gn10112300021012400i251e!tM$5Q!u<%3O2!s0&2O2f0O6!tX$2!ue$3!s2&4f3!tL%YS1;Q12f!t>%3f0O1!ss$0f3f4f0O6i261H!s9$6!sC%2126i271E!s;$7i282Hp!s2$8!s`%!s+$1!wc-Q19!v8A85S1<Q11f5f4O3!v</8US1=g0090S1>!s^$1g009JS1?f3!x9$:XS1@O3Q!sE'Q!s@+;gS1A!s@8=6S1B!v&&!s=->FS1CO3O2O!tP$=Q!tI$?WS1Dg00@3S1Eg00@QS1F!sV$A6S1Gf3O1O2Q1DQ!s2%g00BES1Hg00BcS1Ig00CHS1JQ1JQ1FO1O1S1KO1S1LO1S1M!t9,Q!t4$CmS1Ng00DKS1O!t&-!s2$Q1HQ!sc%P!s^%!v1,E]S1Q!sJ%E!t6%!uo/!s@&N!uj,Q!sv+!sR$!uj%O!wh$3O1f1!vT05O1Q!w'4!s;$A!s;7!vy0!s8$!vt2!uH$!tu%Q1Gf6!v`-6O1Q!v42Q1NQ1O!sL-!s2$Q!uz2Q1Q!s=%!uu86!uu46!uu9!tm67!tm-7!tm<!sL,!s2$!tm77!tm<7!tm47!tm5Q13f7O1f0!tq59!tq-9!tq<:!tq-:!tq9:!tq<:!tq4:!tq7!t@1;!t@-;!t@9;!t@<;!t@4;!t@3Q13f;!v1/!tD$=!tD-=!tD9>!tD<>!tD4>!tD3g00FmS1Rg00GKS1S!sD$J!s%-I!~H+TO1S1U!s2%VO1S1WfBO2Q1SfB!s\$I!sY-!s\,XO1S1YO1S1ZO1S1[O1S1\!tH&GhS1]g00HHS1^Q1]f0O2S1_!t}$]Q1RQ1SQ1WfC!t4%CQ!s_%f0O3!sF$!sL1E!sL%E!sL0!#7C,]!s1'f1Q16fEg00HbS1`g00J5S1afFQ1WO2fCO2S1bO2!sX-g00JRS1cfF!v='[!uS%dO2S1e!su'JoS1fQ1AfC!wj%!sf+Q!sa+I!s%'YO1!s$%S1gO2!sh$Q1fQ1B!scAV!sY%h!sY/C!t>DJ!s+'!wZ&iO1S1jO1S1k!s7%l!wU$LAS1m!vL3!sr0!so%UO1S1n!u5'o!tZ&g00LcS1pfC!zq%!sh6!yk/X!sf'q!s,%r!sm,N8S1s!smAIQ!tO,t!s`,OJS1ug00P`S1v!v5>!tW/T!wP'O1S1w!vw+ug00R2S1x!smA!v3%j!sh,y!sh0SHS1z!shD!sk%K!si'{!s,%|!sp0TUS1}!xXA!s^&~!v-,UdS20!~{'!tUGL!u?+21!sm,W8S22!xFDk!s`'3!u/'20!#3s&!tJ'6fEfCO2n010!s#$20000!s4>1!s4~!s4b!#En%BO2O3Q13fCO1pB1127i292Eb!s2$9f1!#4U2DO2Q1SfD!#4U%S24g00XNS25!#4^16fDQ1`Q1afE!#4G$B!va%!tD$AO2S26O3fDQ1bfB!t0$]Q1=!t<+f1f0O2Q!s|%!s=&f!s6%S27!s6&1!s6&8O2!#J8$S29Q1=Q28!sG&0!sG$O2!s},2f1!s}&S2:!s[%Q2:!t1,3!tA%27!sy'g00Xn!t\%f1n20!vb'1!x[$000i2:2b2pB012:i2;2b!#I'$;!uJ&29!vh$:!s+$;f0!ve&GO2S2;Q1SfG!vh$S2<!#J1$!uy'2;Q!vq+]Q2<!u@+!vB+!sn$H!vC+!s;&fH!sv$!vX,!#D@,FO!#Dj5!s;$A!s;7!#Dj/!s8$!#Dj>afI!xV$S2=O2Q1DQ2=!#A29F!#>R,!sa$!#>R4!s=$!#>R7!s@$!#>R/!s8$!#Dl2O2f0!vG0J!vG4K!vG/!#M:$!vz,!z>0D!yM%!yz'>Q1D!sF&!sU+!yn/?!yn'?Q1D!#R8$!yb+YO!yb?!#Qq$i2<1n!s1$<S2@!tj&2>!yX$2!s+$<S2Af0fMQ1\f!v?$D!s2$O2Q2@Q2Af0Q1WfOf4!sA$!s2$O2g00YoS2B!xV0M!vl+!s;3!#>'-!#AP-JQ1Z!#9h+!#6m+C!sk=!#:L-I!s/-q!sn5O1S2D!z5/MO!#FW>!z:,P!z:&EO2S2F!z=$E!z=$S2!|y$H!zC3MO1O2S2I!zF&M!zF&S2JO2S2K!z20M!zL<M!zL4!u#4S2LO2S2!tY$N!sK$<g00ZJS2Og00[6S2Pg00[bS2Q!#PM$\KS2R!s1%]!s|%!tI&2S2Sg00]US2T!sF%^>S2UQ!s%'g00^]S2!#BB$2WO1S2XO1S2YO2S2ZO3S2[Q!s`$Q2!vJ$\O3g00_<S2]O2S2^Q1<Q2OQ!s/,PQ!tb$Q!s^,XO2S2_O3Q!sY%`!sP'`!sbFUQ!ti$2!sd+a!sd-:Q2O!vP$!s$&S2b!s,%cQ10!sB$g00_hS2dQ11f!v&$eg00`FS2f!#\d&`dS2gg00aHS2h!s;'b3S2ig00bRS2jQ2jg00c2S2kg00cRS2lQ!sQ&Q2iQ!sG$Q!sB$d6S2m!sB;ZS2n!wG%eES2o!wj$FO2S2pg00ehS2qg00fOS2r!sA$NO2S2sO4g00g2S2tO7S2uQ!tI9Q!tD9Q!t?$Q2pQ2qQ!s}%2CO2S2vO4Q2tO7!sueDO2S2w!su+!s^K!{R'2S2x!sc&S2yO7O7O7S2zQ1mQ2jO1Q2zO8S2{g00gR!t%,kO2S2|g00h4f0f2Q1^Q1]Q25!#6Y&g00hff0f2!#6[%dg00iR!vt%f1O3O4S2}i2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?i2@4__x!#==$!#6]$!~0&f0!~'$S2~!s9/!#51/f0Q!#4O+f!#DN'O3S30!#4M&!sQ'!~y%S3!t/-1!st21!st/!#3?,S3!#:d%!#c~'12@f0Q1?fNO1fHO2i2A7__arith!uM$AQ2BQ2HQ2M!s/$FQ2G!uQ$!|g%!|S'Q2eQ!|?&Q2g!yHV!xb%WO2S33g00j1S34Q2p!yM'!x\+!skF!#5+'35Q34g00jX!ys&33O3S36!s{&O8Q2|Q2}!xM%!xA%!x8%!x0-DQ1W!#=$$!#8e/!tz'7!vh3fQ!#=h$!vX$!vFvpQ34!u_'\O2S38!vAP36!sf-MO2S39!v+Pf0!#>M$1DQ37!sh$!uu43!uu'O4!yH$KQ2L!s/$IQ2Jp-0!v4Xg00k;S3:!vPVsQ!y`/S3;g00k_!sX7f3O6S3<!vj-3;!v5Ci2B4__p!~S%BS3=!uX'!#>Q%!#Br$!yV&N!#Ct+!vO%!s+$BS3>f0!#>n%N!#>n%!s2&f@O3!vl%!vX[Q!vS:3<!z$NPO2S3?!va+@!vA/@!vAC!v9'!u9+=f!ya'!#Ho%Df!t2%!v97B!v9&N!v0&!v96O!#@\$!#>^1R!s+$SQ!#?=$\!#>\&3C!sP&!s/0!#>e-S3D!}eO!#;f[35!#<RBuQ!#;8$S3E!w6,EO8S3F!}cF!#9s,!#E:-2~Q!#9I$!#9G/!sH/31Q!#8u$S3G!#8v2Q!wA$?!~B,O4O4!#Ov2MO!#Ov5!s;$A!s;7B!#Hg3!#Ov+2NO2e!t:$6i2C2H!#tK$Ci2D2H0!s2$D!s8%!uo$D!s+$6!#Ly$!#Lw'1012!#M$%!sR$9!sv%!u+2Q1bO1S3H!u023H!u+23H!u$/3H!#o`A!s}&I!#63%I!#Qr8!sL&J!sL&J!#Qr5!sI&K!#JP63K!#JL-3K!#Qn6eQ13!sj$ef0O4!vG$7!s+$9!s]$]Q24g00lCS3LO!#gH9Q1cfEQ1dO2!#Y}%fQ1A!#Yv&!sL3g!sL/B!sL;h!sL/C!sL;lO2Q!#eY8EQ!#e?&DQ1pfB!#_r5EQ!#ds&DQ1s!sI;t!sI+uQ1v!tW;w!sL/x!sL;y!sL/z!sL;|!sL/}!sL;!#c<%DQ!#c7,!sQ9!#bx&DQ22!u\:!#ba&D!#ba-!st&6fDfB!#ba~!#ba~Q26O3Q1e!uh$!#p7'cfG!zl$!#p$1cfI!s=-!#oq<I!{G&GO2S3M!vm4J!{J$S3N!sR,BfG!wa6J!{M+!sL%C!sL;!{M=J!{M+IQ1pfG!xL6J!{M+IQ1s!sI;t!sI+!{M$!tW:w!sL/x!sL;y!sL/z!sL;|!sL/}!sL;!{M&I!{M/!sQ9!{M'IQ22!u\:!{M'I!{M/!st&6fIfG!{M~!{M~!#jz'F!#jz&G!#jz+E3Eb!#=>$E!#j{+cfH!{P$S3OQ!#jg5H!{G&F!v9%!t&$EO2S3PO3fHQ3MfFQ!#`g-2C!#`c12C!#Q-0!s7$!#_N+2C!#:#2S3Q!#;k6!x6%S3R!s=$!s5$!#Ke%SO2S3T!#_K2!sU&U!#G[%!sU$PO2S3VO2S3W!#;}-!sC%!#_K7!s@$!#_K/!s8$!#_K/3XO2S3YO2S3Z!#HK2g00lcS3[!#C@%!#DV&!#D?VvQ2qQ2s!#Yk_!sj%v!sjf!#ZLI!sS%!#Z<&!s$%!#En:Q3Qf!#B\$AQ2BQ3TQ3Y!s/$RQ3S!#LJr!#Ra@5!#Ow1\Q!#OZ0\!#L?J]!#OR0!#4d%!#OW-!s9&!#O\9^!#LI%GfH!{V&!s2&f>!#O\~!#O\D!#Uk'S3_!v8/_!v8K`!#OQ4!#Ft%Df1!#V53!v-'a!v-&!~u,H!#8,$!v32!#VW$3WQ3X!s/$UQ3VQ3=Q!#SM,HO!#SM+HO1f:!sb'Q3AQ!#Pb0!t2&!sN2!#Pb%1Q!#Os+g00mAS3b!s<$!~S%f1Q!s6%!#ge$2O2f2!sB'O4O4S3c!#X#Dm_S3d!sB6!wn5g00nCS3e!ws'!#gH$iO2S3f!#dh,dO2!x-+gg00nc!t+53eO5S3hO6!xL,F!#X:DF4__x!#z2$F!v>&!#9`'!tG%!#9]$3G!#Pk+2!#6|5f2!#6w,f2!#6r2i!$G|-!y:-Ff0fKQ1Q!wq$2f9O4!ws'!#Q<4A!#Q82A!#Q42A!#Q0/A!#O--3ZO2e!#P-23MO1S3j!#P-2j!#P-2j!#P-/j!#P-B!s}%k!#38$3k!#P-9!sL%l!sL&l!#P-6!sI%m!#P-7m!#P-/m!#P-;3M!#P-4E!xR&3OQ!#P%@I!#O['!#??$B!#??&!sL3h!sL/C!sL;!#G4<I!#G4'HQ1p!#~6&!sI3r!sI+s!sI;t!sI+uQ1v!tW;w!sL/x!sL;y!sL/z!sL;|!sL/}!sL;!#G4%H!#G4-!sQ9!#G4&HQ22!u\:!#G4&H!#G4-!st&6fHfF!#G4~!#G4pQ3PO3Q3N!uZ$!#OM,K!z8$!#OM3M!s=-!#OM<M!zk&KO2S3n!v_4N!zn$S3o!sR,CfK!wS6N!zq?N!zq+MQ1pfK!wp6N!zq+MQ1s!sI;t!sI+!zq$!tW:w!sL/x!sL;y!sL/z!sL;|!sL/}!sL;!zq&M!zq/!sQ9!zq'MQ22!u\:!zq'M!zq/!st&6fMfK!zq~!zqs!#Mm$J!#Nq&K!#Nq+G3Eb!s3%G!#Nq-L!#VV%p!#Nq6L!zk&J!v'%!t&$IO2S3qO3fLQ3nfJ!#Nq0D!#Nq2D!#Nq2D!#Nq/D!#Nq4r!#Nq7!x$$S3s!#FA%KO!#Nq&tO2S3u!#Nq2!sU&v!#C#%!sU$PO2S3wO2S3x!#NW/!sC$!#Nq7!s@$!#Nq/!s8$!#>}0yO2S3zO2S3{!#G`3!#Nlgw!#Nlew!#Nlew!#NlNw!#NlOr!#Nl/uQ3z!s/$sQ3tQ3]Q!#L&,LO!#L&+LO1fB!#H9+`Q!#IJ5L!#IJ&!sS0!#IJ%xQ3y!s/$vQ3w!#IJ1LO!#IJ+L!#J--!#IJ4!t2&!sN2!#IJ'!#s1;!$2o'YO1S3|O2S3}O3Q2Z!#sD'~!#s;&!s/-3D!#s?$!y{,!#IlBQ!#IgIQ!#Ib'!#IW/g!#IW+40Q!#I</!t>N3gg00oG!#J:941O6S42!#J=/S43!#OhG!#J:6g!$@v1cf2!#JO$3LO3Q3i!#J:+3!#JO63!#JO-3!~P244!#JO1!#JU4OQ1Q!x|$2f6f=O5!#JW<B!#JW2B!#JW2B!#JW/B!#JW/{!#JW6nO1S45!s~245!s~245!s~/45!#JWC!s}$6O2Q1DQ46!#JW:!sL$7!sL&7!#JW7!sI$8!#6q648!#6m-48!#JW<n!#JW4G!xZ&3p!#JWAM!#J1'!#:}$C!#:}&!sL3!#B><M!#B>'LQ1pfJ!#?=5M!#B>'LQ1s!sI;t!sI+uQ1v!tW;w!sL/x!sL;y!sL/z!sL;|!sL/}!sL;!#B>%L!#B>-!sQ9!#B>&LQ22!u\:!#B>&L!#B>-!st&6fLfJ!#B>~!#B>bQ3qO3Q3o!uL$!#I{,O!y\$!#I{3Q!s=-!#I{<Q!z7&OO2S49!vQ4R!z:$S4:!z=:R!z=+QQ1pfO!w<6R!z=+QQ1s!sI;t!sI+!z=$O!xP6R!z=+!sL%x!sL;y!sL/z!sL;|!sL/}!sL;!z=&Q!z=/!sQ9!z='QQ22!u\:!z='Q!z=/!st&6fQfO!z=~!z=e!#HC$N!#IG&O!#IG+H3Eb!$Rg$H!#IG-P!#PP$4;!#IG6P!z7&N!uu%!t&$MO2S4<O3fPQ49fN!#IG/!vM&!$CI$4=!s?5!$RP1!s<'!$Qt,!sh'!#7q&S4>!#7p$S4?!#Ia7!x4$S4@!#Cx%OO!#Ia%4AO2S4B!#Ia2!sU&C!#C>%!sU$PO2S4DO2S4E!#IG/!sC$!#Ia7OO!#Ia2OO!#Ia24FO2S4GO2S4H!#Iaxx!#Ia/S4I!sm_!#Id`x!#IdNx!#Id/S4J!#IgA4?!#Ig-4BQ4G!s/$@Q4A!#Ig1PO!#Ig+PO1fF!#IgAP!#Ig&!sS0!#Ig$4EQ4F!s/$CQ4D!#Ig1PO!#Ig+P!#Jx0!#Ig2!t2&!sN2!#l35!#Hj~!t;$h!#Hj,K!#Hj[40Q!#HO$L!sd+43O8!#HL[h!#HL6g!#HL&!s;+3!#Ha,44!#HL+4!#Ha64!#Ha-4!}P1!#H^7!#Hd4SQ1Q!wy$2f6f:fAO6!#Hf<C!#Hf2C!#Hf2C!#Hf/C!#Gf-4H!#Hf549O1S4M!#Hf2M!#Hf2M!#Hf/M!#HfB!s}%NO!#H@$N!#Hf9!sL%O!sL&O!#Hf6!sI%P!#Hf7P!#Hf/P!#Hf;49!#Hf4H!x_&4;!#HfAQ!#H@>Q!#A%'PQ1p!$H%&!sI3r!sI+s!sI;t!sI+uQ1v!#;O&!sL3w!sL/x!sL;y!sL/z!sL;|!sL/}!sL;!#A%%P!#A%-!sQ9!#A%&PQ22!u\:!#A%&P!#A%-!st&6fPfN!#A%~!#A%TQ4<O3Q4:!u>$!#H2,S!y$$!#H23U!s=-!#H2:!y[8V!y[$S4QQ16fUQ1pfS!v]6V!y^+UQ1s!sI;t!sI+!y^$S!wq6V!y^+!sL%x!sL;y!sL/z!sL;|!sL/}!sL;!y^&U!y^/!sQ9!y^'UQ22!u\:!y^'U!y^/!st&6fUfS!y^~!y^W!#FO$RO2S4RO3Q13fS!#GV+I3Eb3!s3$I!#GV-T!#N'%S!#GV4!y['!s|$QO2S4TO3Q1;!sH55!s--p-0f0g00okS4Ug010H!%Fb/!s#$pB0125g010dQ4Rf0O6Q!sR$1@!u'&f0!$Qk%6!#6I,I!#6I&S!#6IAU!#6+'TQ1pfR!xK6U!{L+TQ1s!sI;t!sI+!{L$R!y_6U!{L+!sL%x!sL;y!sL/z!sL;|!sL/}!sL;!{L&T!{L/!sQ9!{L'TQ22!u\:!{L'T!{L/!st&6fTfR!{L~!{LHQ!z6$4Q!u0$!#5v,W!xU$!#5v3Y!s=-!#W&<YQ1pfW!v/6Z!y0$S4V!sL&s!sL;!y3&Y!y3&W!wF6Z!y3+!sL%x!sL;y!sL/z!sL;|!sL/}!sL;!y3&Y!y3/!sQ9!y3'YQ22!u\:!y3'Y!y3/!st&6fYfW!y3~!y3I!#4M$V!#Ux&W!#5H+J3Eb4!s3$J!#5H-X!#;M%W!#Ux6XQ1pfV!v%%!t#$UO2S4XO3!s@%WO1fV!#Uy0?fWO!%%v5WO!#Ut3!s;&!%$i/!sb$!#D}0!#Ul7!wd$S4Y!#O}%!s]$MO2S4ZO2S4[!#Ul2!sU&\!#OC%!sU$PO2S4]O2S4^!#UR/!sC$!#Ul7!uO,!s80!#Ul0_O2S4`O2S4aQ1!#rPI!s%-3|O1S4bO1S4cO1S4dO1S4eO1S4fO2S4gO3S4h!sa&4eO2S4i!#r~&4j!t9&!s/Y!to+!t-,dO2S4k!t-+l!%$&,!sb%!s84!%$z'!sA+!s/>!%%O+!sw=!t16a!se<!%&Z8!$j>&S4m!%&&+O3S4n!s5/!s$A!#Tq~!#Tq/o!#Tq,oQ3hO6S4p!#TtV!tAMl!tA+!#UN%q!#V4WK!sd&r!sdC!#VV,!sH;2!#yJW:!uh9!v#@3Q34Q3f!#]o>!vT/34Q!$zT'!vN+s!t|,{O8!s$'S4t!#Y%[o!%;>&4u!s>,2!#Rp$3LO3S4v!s>,3!#YY$!s>%w!s>,4!#Y\+S4x!s>,5!#Y_+S4y!s>'!%Eb&6O2Q1Sf6!%Eb%!sM&z!#Yq+6!#f}%{!s9/!%'H06!%'H-6!#fk-|!#7z&!sQ'7!st&}!s9/!st17!st/7!st/~!st%S50!#[:=!#[L@[Q1?fX!#[L'>fBfFfRO9!#bn,[Q4`!s/$YQ4Z!#bn1XO!#bn+XO1fN!#bnAX!#<9$!sS2!#bn%^Q4_!s/$\Q4]!#bn1XO!#bn+XO1fJ!#bn<!t2&!sN2!$,WC4iO3S51Q!#8?+52!sS&!s/5!se+51!#8{&cO2S53!sb+4!sY'!s/I!$-F&!#6sY!#5zD!#5+D!#4h~!#4h+!#34,3F!#34,55!#34O4uQ4vQ4wQ4xQ4yQ!}W2!#@M-4{Q!},%!}'0!sH0}Q!|Y%S56!|W_Q!|W4I!|W'!$|Z8WO!$|Z5!s;$A!s;7B!#DX3!#e;,a!#e;5!#LA%1S57!t6257!t2257!t-/57!${`C!t%+8O2Q1DQ58!${d:!sP+9!sP&9!${h7!sM+:!#EU65:!#EQ-5:!#eK;!sn'!#eO2J!sa$]Q4W!#V+AY!#Ua'XQ1s!#Is&!sI3t!sI+uQ1vfVO2!sL7w!sL/x!sL;y!sL/z!sL;|!sL/}!sL;!#OT%X!#OT-!sQ9!#OT&XQ22!u\:!#OT&X!#OT-!st&6fXfV!#OT~!#OT8Q4XO3Q4V!tz$!#US,[!w|$!#US3]!s=-!#US<]Q1sf[!uy6^!xW$S5;!sL&!xZ$[!vm6^!xZ+!sL%x!sL;y!sL/z!sL;|!sL/}!sL;!xZ&]!xZ/!sQ9!xZ']Q22!u_:!xZ']!xZ/!st&6f]f[!xZ~!xZ;!#Sy$Z!#Tz&[!#Tz+K3Eb5!s3$K!#Tz-\!#ZK$5<!#Tz6\Q1sfZ!#Tz,YO2S5=O3!s@%[O1fZ!#Tz2[O!#Tz5[O!#Tz5!s;$!#Tz/!sb$!#TzE!wV$S5>!#B1%!s]$MO2S5?O2S5@!#Tz2!sU&A!#AO%!sU$PO2S5BO2S5C!#6S-!sC%!#Tz7!uO,!s80!#Tz/5DO2S5EO2S5!#Hs'!#As9!#Tz'4fO1S5GO2O3S5HQ4g!#AG'I!#@{&!s/~!s/~!s/_!#D\+HQ!#DQ,J!sE'!#T\&!s85!#U:'!sA+!s/>!#Ug4!t18!#UNN!s$M!#Ux~!#Ux/r!#Ux+5!$'k$S5L!#T`Wo!#Qv$5M!sd+4tO8S5N!#Qn[r!#Qn&5O!s>,2!#R-$3LO3S5P!s>,3!#R-,5Q!s>,4!#R-,5R!s>,5!#R-,5S!s>,6!#R-,5T!s>'!#R-&7O2Q1Sf7!#R-/5UQ50!#G6+!$JG$S5V!s9/!#Q;08!#Q;-!$Ji,S5W!#51$S5X!#GbO!#Gh4_Q1?f\!#Gh1JfVO:!#QC+5@Q5E!s/$>Q5?!#QC1\O!#QC+\O1fR!#QCA\!#QC&!sS0!#QC$5CQ5D!s/$AQ5B!#QC1\O!#QC+\!#RT0!#QC2!t2&!sN2!#QC1!#c@a!#cmbb!%dn+5Y!#3-&!s/I!#Qm6O!~z_!~%E!}e-55O8S5Z!}eP5OQ5PQ5QQ5RQ5SQ5TQ5UQ56!{s0!#;x-5VQ!{I%S5[!{GeQ!{G6M!{G'!#P38[O!#P35!s;$A!s;7B!#?i3!#O/+5F!#P36!#Fy$1S5\!#P32\!#P32\!#P3/\!#P3C!t%+]O!#Oa$]!#P3:!sP+^!sP&^!#P37!sM+_!#P37_!#P3/_!#P3<!sn&!#P32K!sa$]Q5<!#P3A]!#Oh'\!#J4%ZO!#HG4]!#J4'!sL%x!sL;y!sL/z!sL;|!sL/}!sL;!#J4%\!#J4-!sQ9!#J4&\Q22!#G?&!sI33!st/H!st06f\fZ!#J4~!#J4&Q5=O3Q5!&%4$!#OZ,_!wK$!#OZ3a!s=-!#OZ<a!w~&_O2S5`!uq4b!x%$S5a!sR,xf_!ve6b!x++!sL%z!sL;|!sL/}!sL;!x+&a!x+/!sQ9!x+'aQ22f_!x+6b!x++a!x+/!st&6faf_!x+~!x+,!#N'$^!#O+&_!#O++L3Eb6!s3$L!#O+-`!#S|%b!#O+6`!w~&^!u=%!t&$]O2S5cO3f`Q5`f^!#O'2_O!#O'5_!#O'6_!#O'3!sb$!#O'E!wG$S5d!#?q%!s]$MO2S5eO2S5f!#5F0!sv&2S5g!s9$!s6%!#O,%hO2S5i!#5M-!st%!#O,7!uQ,!s80!#O,0jO2S5kO2Q!#?Z-!%}15!%|h=a!sA=!se~!se=`!sA4!snG^!seZ!#|#0!s$[!#M8~!#M8/t!#M8,l!#M8%m!#M8V5!#zr%5n!#BQ+NO8S5o!#M8[t!#M8'p!s>,2!#MP$!#Ka$q!s>,3!#MP-r!s>,4!#MP-s!s>,5!#MP-t!s>,6!#MP-!#yH,7!#MP-!#yH'!#MP&8O2Q1Sf8!#MP0wQ5X!#D[+9!#MP%x!s9/!#MP09!#MP-9!#MP-y!#3V$S5z!#E/U!#E54cQ1?f`!#E53NfZO;!#MX,fQ5k!s/$dQ5e!#MX1`O!#MX+`O1fV!#MXA`!#MX&!sS0!#MX%iQ5j!s/$gQ5h!$`pD!$^Q?!%wo$!$^Q&!$^H;5g!$^H'!t>axQ34Q!%uL'!t>=h!t>'!#O81!%sp8!s/s!#N<&S5{!#3u4S5|!#N6N!#3#C!~c/ZO8S5}!#N6PpQ5qQ5rQ5sQ5tQ5uQ5vQ5wQ5[!|\0!#N9/xQ!|2%S5~!|0kQ!|08Q!|0'!#NA8_O!#NA5!s;$A!s;7B!#?#3!#M=/!#>L2vO!%V/$v!#L`&5jO!#Kq&!#Ni05`O1S60!tZ260!tV260!tR/60!#NeB!s}%!~$$DQ6!&aT9!sL&2!sL&2!#N]6!sI%!%+26Q6!%+3-!s4$!#NY95`!#NU4L!s]$]Q5b!#NUAa!#N/'!#DU$x!#DU&!sL3y!sL/z!sL;|!sL/}!sL;!#I%%`!#I%-!sQ9!#I%&`Q22f^!#I%5a!#I%'`!#I%-!st&6f`f^!#I%xQ5cO3Q5a!t^$!#My,c!vo$!#My3e!s=-!#My<e!wJ&cO2S64!uc4f!wM$S65!sR,zfc!vW6f!wP+!sL%}!sL;!wP&e!wP/!sQ9!wP'eQ22fc!wP6f!wP+e!wP/!st&6fefc!wPz!#LA$b!#ME&c!#ME+M3Eb7!s3$M!#ME-d!#Qa$66!#ME6d!wJ&b!u/%!t&$aO2S67O3fdQ64fb!#ME2cO!#ME5cO!#ME5!s;$!#ME/!sb$!#MEE!w9$S68!#?^%!s]$MO2S69O2S6:!#ME3!&e>'6;O2S6<Q1DQ6;!#MH$6=O2S6>!#48-!sw%!#MH7!uT,!s80!#MH/6?O2S6@O!#MH1!$KH?5GO1S6AO1S6BO2O3S6C!#uT,6D!sk&!s/~!s/~!s/`!#Mr-!&MX%6E!#@>4!s$I!#M[~!#M[/w!#M[+6F!#M[$6G!#M[Wl!#M[$6H!#Av+oO8S6I!#M[[w!#M[&6J!s>,2!#Ms$3LO3S6K!s>,3!#Ms,6L!s>,4!#Ms,6M!s>,5!#Ms,6N!s>,6!#Ms,6!#u5,7!#Ms,6!#u5,8!#Ms,6!#u5'!#Ms&9O2Q1Sf9!#Ms/6RQ5!$<w,!$7Y$S6S!s9/!#Ms0:!#Ms-!$7{,S6T!#4+$S6U!#Di[!#Do4gQ1?fd!#Do5Rf^O<!#K@%2BQ6:Q6@!s/$8Q69!#M{1dO!#M{+dO1fZ!#M{Ad!#M{&!sS0!#M{$6>Q6?!s/$<Q6=!#M{g!{e$!#6e$V!#LnB6<!#N-h6V!#N-H6=!#N-9!#7B:6AO2O3Q!$['+6W!#4M&!s/~!#um=!#4nM!#3uD!#3Y-}O8S6X!#3YO6JQ6KQ6LQ6MQ6NQ6OQ6PQ6QQ6RQ5~!}=0!#<8-6SQ!|k%S6Y!|iqQ!|i:U!|i'!#N\8cO!#N\5!s;$A!s;7B!#@>3!#M4/!#?c2xO!#N\$x!#L_&6?O!#N\864O1S6Z!#N\2Z!#N\2Z!#N\/Z!#N\B!s}%[!tU%6[!#N\9!sL%!&Se%6\!#N\6!sI%]!#N\7]!#N\/]!#N\;64!#N\4!#92&66!#N\Ae!#N6'!#El$z!#El&!sL3|!sL/}!sL;!#Id%d!#Id-!sQ9!#Id&dQ22fb!#Id5e!#Id'd!#Id-!st&6fdfb!#IdjQ67O3Q65!tP$!#N$,g!v;$!#N$3i!s=-!#N$<i!vn&gO2S6^!uU4j!vq$S6_!sR,}fg!vI6j!vt+i!vt/!sQ9!vt'iQ22fg!vt6j!vt+i!vt/!st&6fifg!vtl!#LH$f!#ML&g!#ML+N3Eb8!s3$N!#ML-h!#Q4%`!#ML6h!vn&fO!#ML+eO2S6aO3fhQ6^ff!#ML2gO!#ML5gO!#ML5!s;$!#ML/!sb$!#MLE!w'$S6b!#?/%!s]$MO2S6cO2S6d!#ML3!'8@'6!u3$f!~z$e!#ML%!yB$h!#3$-!sw%!#ML7!uT,!s80!#ML0iO2S6jO!#MLK6BO1S6kO2S6lO3S6m!#=>-n!#<<&!s/X!#r->!#sf?!$@k@!#KD~!#KD/y!#KD,!$o,%6!$o,W6F!#KD%!$`M+6IO8S6r!#KD[y!#KD'!#q1,2!#K\$!#I=$!#q1,3!#K\-!#q1,4!#K\-!$kS,5!#K\-!$kS,6!#K\-!$kS,7!#K\-!$kS'cf8!#K\-z!s>,9!#K\-{!s>'!#K\&:O2Q1Sf:!#K\0|Q6U!#AE+;!#K\%!$k8,;!#K\1;!#K\-;!#K\-!$k8&70!#Aqa!#Aw4kQ1?fh!#Aw7VfbO!xP%!#Kd$dQ6j!s/$bQ6c!#Kd1hO!#Kd+hO1f^!#KdAh!#Kd&!sS0!#Kd%hQ6i!s/$fQ6g!#KdmeO2S71!#JLCf!#Kdh71!#KdIg!#KdB6C!$m5,7!$l{&!s//!#r$&!#JFN!~wD!~[/XO8S7!%r%P6sQ6tQ6uQ6vQ6wQ6xQ6yQ6zQ6{Q6|Q6Y!|&0!#JI/}Q!{X%S74!{VwQ!{V<Y!{V'!#JQ8gO!#JQ5!s;$A!s;7B!#=C3!#JQ0!#<h1zO!#JQ$z!#JQ'iO!#JQ9^O1S7!%r|27!%r|27!%r|/7!%r|C!s}%!%r|%7!%r|:!sL%!%r|%7!%r|7!sI%!%r|77!%r|/7!%r|<6^!#JQ4!#\E&6`!#JQAi!#J''!#Bq$}!#Bq&!sL3!#F5%h!#F5-!sQ9!#F5&hQ22ff!#F55i!#F5'h!#F5-!st&6fhff!#F5\Q6aO3Q6_!tB$!#Iu,k!u_$!#Iu3m!s=-!#Iu<m!v:&kO2S7!%o#4n!v=$S7:!sR%!v@-k!v@6n!v@+mQ22fk!v@6n!v@+m!v@/!st&6fmfk!v@^!#H=$j!#IA&k!#IA+O3Eb!'EQ$O!#IA-l!#LM$7!%k&7l!v:&jO!#IA+iO2S7<O3flQ79fj!#IA2kO!#IA5kO!#IA5!s;$!#IA/!sb$!#IAE!vu$S7!s=%!s5$!#IA$7>O2S7?!}b1PO2S7!%kH$P!s4&AO2S7!u,/Q!sj%!#I47!uG,!s80!#I4/7CO2S7DO!#I4LkO1S7EO2S7FO3Q!&/S$]O2S7G!#:m&!s/X!$<KP!#IC3!tL]!&}^-!s$G!#J'~!#J'/|!#J'+7H!#J'$7I!#J'W!$c8%7J!#>N+rO8S7K!#J'[|!#J'&7!#mq,2!#JC$3LO3S7!#mq,3!#JC,7!#mq,4!#JC,7!#mq,5!#JC,7!#mq,6!#JC,7!$d$,7!#JC,7!$d$,8!#JC,7!$d$,9!#JC,7!$d$'cf:!#JC,7U!s>'!#JC&;O2Q1Sf;!#JC/7VQ7!$d@,<!#JC$7W!s9/!#JC0<!#JC-<!#JC,7X!#3>$S7Y!#Akg!#Aq4oQ1?fl!#Aq9ZffO!xj%AQ2BQ7?Q7D!s/$=Q7>!#JK1lO!#JK+lO1fb!#JKAl!#JK&!sS0!#JK$7BQ7C!s/$@Q7A!#JKf!#I$D7@!#J@h3?!t>JA!#J@Cm!&>p,7Z!#4M&!s/4!$=o=!s\9!#54:!#4tM!#3{D!#3_,73O8S7[!#3_O7LQ7MQ7NQ7OQ7PQ7QQ7RQ7SQ7TQ7UQ7VQ74!|q0!#;3-7WQ!|G%!|B}Q!|B>]!|B'!#K78kO!#K75!s;$A!s;7B!#?93!#Ig/!#>^2}O!#K7$}!#I:&7CO!#K7879O1S7!$f#27!$f#27!$f#/7!$f#C!s}%!$e{%7!$e{:!sL%!$ew%7!$ew7!sI%!$es77!$es/7!$es<7!%uM5!#9K&7!%uMBm!#Ji'l!#GO-!#Dl%!sQ2!#GO&lQ22fj!#GO5m!#GO'l!#GO-!st&6flfj!#GONQ7<O3Q7!%qP3o!u'$!#J[3q!s=-!#J[<q!u^/oO2S7!$cT4r!ua$S7a!sW&2fo!ud6r!ud+q!ud/o!ud'qfo!udP!#H{$n!#J#&o!#J#+P4Eb1!}X%P!#J$-p!#LX%!$a07p!u_/nO!#J,+mO2S7cO3fpQ7`fn!#J,2oO!#J,5oO!#J,5!s;$!#J,/!sb$!#J,E!vm$S7!$a5&!s]$MO2S7eO2S7!$Ig1O!sU'!$a4$!s5$!#J5%hO2S7!$a3-!t1'!#J65!sA'!#J7,!s9'!#J80jO2S7kO2S7lQ1!#J;H7EO1S7mO2O3S7n!#lF,7o!#:2&!s/X!tA+7nQ7F!s{+p!sE'!#J,&!s85!#J?+p!s/E!#K84!t18!%]X~!%]X[~!#JL,q!&3K[7H!#JI%!%NS+7KO8S7s!#JI[~!&3N6|!#Gg%!s;,3!#J[+!s;,4!#JX+!s;,5!#JU+!s;,6!#JR+!s;,7!#JO+!s;,8!#JL+!s;,9!#JI+!s;,:!&5F6;!&5F,1!#J@0<O2Q1Sf<!#J@-Q7!#dV,=!#J=%t!s9/!#J=0=!#J=-=!#J=-u!#3N$S7v!#@ym!#A#4sQ1?fp!#A#;^fjO?!#Gb%2BQ7fQ7k!s/$dQ7!$aM2pO!#JE+pO1ff!#JEAp!#JE&!sS0!#JE%iQ7j!s/$gQ7h!%0#1pO!%0#+p!#KV0!%0#2!t2&!sN2O4!&D9w35Q!'S{G!sjE!&g`,!sSF!&f0-!#K[<j!#K[+!#F:6oO!#F:5!s;$A!s;7!#F:/!s8$!#Dj+7l!#Ej6`O1S7w!#Ej2w!#Ej2w!#Ej/w!#EjC!s}$!$6}%7x!#Ej:!sL$y!sL&y!#Ej7!sI$z!#Ej7z!#Ej/z!#Ej<!$]+5!#Ww&7!$]+Bq!#E?'pQ22fn!#BY5q!#BY'p!#BY-!#@t%6fpfn!#BY@Q7cO3Q7!$Z_3s!tJ$!#E13u!s=-!#E1<uQ22fs!t}6v!t}$S7{!sL&!u$,s!u$'ufs!u$B!#CC$r!#DM&s!#DM+Q4Eb1!s4%Q!#DM-t!#FE%|!#DM6tQ22fr!t{%!t$$qO2S7}O3!s@%sO1fr!#DI2sO!#DI5s!#DI6s!#DI3!sb$!#DIE!v^$S7~!#6J%!s]$MO2S80O2S81!#DI2!sU%8!#Ow$!s5$!#DI$83O2S84!{@/!sC%!#DH5Q!uO-!s80!#DF/85O2S86O2S87Q1!#DFImO1S88O2S89O3S8:!#g^,8;!sf&!s/Y!tD+8:!#DI,8<!sN'<!#Cb;!sA,!s84!tb\!#DI~!#DIZ21!#DI+8=!#go$8>!#DLWq!#DL$8?!#DL+sO8S8@!#DLZ21!#go&8A!s>,2!#Dd$3LO3S8B!s>,3!#Dg+S8C!s>,4!#hG,8D!s>,5!#hG,8E!s>,6!#hG,8F!s>,7!#hG,8G!s>,8!#hG,8H!s>,9!#hG,8I!s>,:!#hG,8!$Yb,;!#hG,8!$Yb,<!#hG,8!#jo'!#E,&=O2Q1Sf=!#hG/8MQ7v!#De+>!#E0$8N!s9/!#E00>!#E0->!#E0,8O!#45$S8P!#E0s!#E64wQ1?ft!#E6=bfnO@!#E8+81Q86Q2BQ7~Q80!#E81tO!#E8+tO1fj!#E8At!#E8&!sS0!#E8$84Q85!s/$2Q83!#E81tO!#E8+t!#FI0!#E82!t2&!sN2!#fw:7n!#fw,8Q!#3P&!s/4!sW/6l!sW+R!sN'!s/5!sr7!%x=a!#3<D!~x-!#gR:!#Ph,[O8O8S8S!#3DO8AQ8BQ8CQ8DQ8EQ8FQ8GQ8HQ8IQ8JQ8KQ8LQ8M!{^,=!#;207tQ!#Ma$!|K0!sH/8NQ!{y%S8T!{w~!{w-Q!{wBe!{w'!#Hx8sO!#Hx5!s;$A!s;7B!#?u3!#Gx+87!#Hx5!#CT%1S8U!t628U!t228U!t-/8U!#H|B!t%,VO2Q1DQ8V!#I$9!sP,W!sP&W!#I+6!sM,X!#@r68X!#@n-8X!#I0;!sn'!#I42!#ym&7|!#I4Au!#Hi't!#Fg-r!u$%6ftfr!#Fg2Q7}O3Q7{!sp$!#H[,w!sq$!#H[3y!s=-!#H[<y!tL/wO2S8Y!tO%yfw!tO4!#G$$v!#H&&w!#H&+R4Eb1!&tW$R!#H&-x!#II$8Z!#H&6x!tJ/v!up%!t0$uO2S8[O3fxQ8Yfv!#H-2wO!#H-5w!#H-6w!#H-3w!#F/2O2S8\!#H17w!#GZ$]!#9C%w!#9C%S8^O2S8_!#H12!sU&`!#8a%w!#8a%S8aO2S8b!tf-!tM%!z>14=Q!&v2$S8cO2S8dO2S8eQ1!#GgH88O1O2O3S8fQ89!#8M'g!#8%&!s/~!s/~!s/_!#In+f!#;W-h!sN'!s/'!#In5h!s86!$yQ\!s$1!#IK~!#IK/3!#IK,i!#fn[8=!#IH%j!sd+8@O8S8k!#IH[!~m$l!#fq321!#F9'm!s>,3!#I`-n!s>,4!#I`-o!s>,5!#I`-!%IA,6!#I`-!%IA,7!#I`-!%IA,8!#I`-!$W6,9!#I`-!$W6,:!#I`-!$W6,;!#I`-!$W6,<!#I`-!$W6,=!#I`-!$W6'!#I`&>!#I`$>!#I`0yQ8P!#@;+?!#I`%!${7,?!#I`1?!#I`-?!#I`-{!#5g$!#@dvS8|!#@m7{Q1?fx!#@m?ffrOAS8}!#Ik,_Q8d!s/$]Q8^!#Ik1xO!#Ik+xO1fn!#IkAx!#Ik&!sS0O4S8~!t1$bQ8c!s/$`Q8a!#In1xO!#In+x!#K#0!#In2!t5&!sN2O4S90!',>}!#h'C4IQ!''P$!#g/;8c!#g/@wO!#E55!s;$A!s;7B!#<|3!#D1'S91Q8e!#E858YO1S92!t5292!t1292!t,/92!#E4B!s}%3!#D^$93!#E09!sL%4!sL&4!#E+6!sI%5!#E$695!#E$-95!#E$;8Y!#D|4!$?S&8Z!#D|46fxfvO2Q!#A^$fw!#A]$!#@Y$!#@'$!#?Z/Q!w2%!#`e7!#B-+!s80!#`e/96O2S97O2S98Q!#?|/!%^ra!seb`!sA4!snG^!tL~!tL~!tL2!se~!se~!se&!vYb!se[2c!#C'D!s$~!s$@!#DKa8i!#C3$99!#C3+!#C-V8l!#?@$9:Q!#=K6Q!#<x197Q!#;p'96Q90!~}0!%\a~!%\a+!s/t5|!wuE!s$'!w}N!wa-!#^`:!#H8,S!'<MQ9:Q8mQ8nQ8oQ8pQ8qQ8rQ8sQ8tQ8uQ8vQ8wQ8xQ8yQ8T!#D`/!#]u/zQ!#D6$!#D4v!#D1:Q!#D1CiOA!#?k291Q98O2S9;eQ9;e!#W8%!#<23i2S1bn0112S00020101!+jE$!sv$R!s+$S!#Za-!sR&1!sR4Q!sR4P!sR<P!sR4O!sR<O!sR4N!sR<N!sR4M!sR<M!sR4L!sR<L!sR4K!sR<K!sR4J!sR<J!sR4I!sR<I!sR4H!sR<H!sR4G!sR<G!sR4E!sR<E!sR49!sR4>!sR&!&^D$Si2T2Hd!sR$Ti2U2Hs!s2$U!+ZR10!+ZR-0126i2V2Hl!s2$V!sREW2H!,Sv$W!sR+1!sR8!u+%!,QL/i2X2I!,R,$X!s+$2i2Y1c!s1$Yf0O5!s;%o").
Qed.

(** 1.4: gz_oflag takes the 'N' flag (O_NONBLOCK), which lps's open ignores on a regular file
    ([open_ignored_flags]), so every word below is the same as without it. *)
Lemma mo_lor_lf : forall m ce ex nb, Z.lor (gz_oflag m ce ex nb) O_LARGEFILE = gz_oflag m ce ex nb.
Proof.
  intros m ce ex nb. unfold gz_oflag. rewrite <- Z.lor_assoc. f_equal.
  rewrite (Z.lor_comm (Z.lor O_LARGEFILE _) O_LARGEFILE), Z.lor_assoc, Z.lor_diag. reflexivity.
Qed.

Lemma mo_ow_read : forall ce ex nb, open_word (gz_oflag GZ_READ ce ex nb) = 0.
Proof. intros [|] [|] [|]; reflexivity. Qed.

(** Each word gz_open opens with is one the nodes cover ("wx" too). *)
Lemma mo_word_ok : forall md ce ex nb, md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  oflags_okb (gz_oflag md ce ex nb) = true.
Proof. intros md ce ex nb [-> | [-> | ->]]; destruct ce, ex, nb; reflexivity. Qed.

Lemma mo_rd_fl : forall ce ex nb P fs s,
  open_entry P (gz_oflag GZ_READ ce ex nb) = FdFile P (wz 0) /\ open_fs fs P (gz_oflag GZ_READ ce ex nb) = fs
  /\ open_okb s P (gz_oflag GZ_READ ce ex nb) = match fs_lookup (gs_fs s) P with Some _ => true | None => false end.
Proof. intros ce ex nb P fs s. unfold open_entry, open_fs, open_okb. rewrite mo_ow_read. repeat split; reflexivity. Qed.

Lemma mo_wr_fl : forall ce ex nb P fs s,
  open_entry P (gz_oflag GZ_WRITE ce ex nb) = FdFileW P (wz 0)
  /\ open_fs fs P (gz_oflag GZ_WRITE ce ex nb) = fs_set fs P []
  /\ (open_okb s P (gz_oflag GZ_WRITE ce ex nb) = true -> fs_under (gs_fs s) P = false).
Proof.
  intros ce ex nb P fs s.
  destruct ce, ex, nb; (split; [reflexivity| split; [reflexivity|]]); unfold open_okb; intros H;
    (destruct (fs_under (gs_fs s) P); [vm_compute in H; discriminate H| reflexivity]).
Qed.

Lemma mo_ap_fl : forall ce ex nb P fs s,
  open_entry P (gz_oflag GZ_APPEND ce ex nb) = FdFileA P (wz 0)
  /\ open_fs fs P (gz_oflag GZ_APPEND ce ex nb) = append_open_fs fs P
  /\ (open_okb s P (gz_oflag GZ_APPEND ce ex nb) = true -> fs_under (gs_fs s) P = false).
Proof.
  intros ce ex nb P fs s.
  destruct ce, ex, nb; (split; [reflexivity| split; [reflexivity|]]); unfold open_okb; intros H;
    (destruct (fs_under (gs_fs s) P); [vm_compute in H; discriminate H| reflexivity]).
Qed.

(* ------------------------------------------------------------------------- *)
(* The ghost around the fresh fd                                             *)
(* ------------------------------------------------------------------------- *)

Section WithCeiling.
Context {CE__ : Ceiling}.

(** open's guard, on a name no fd names whose file, if any, is empty. *)
Lemma mo_guard : forall s P fl, fd_names_path (gs_fds s) P = false ->
  (forall d, fs_lookup (gs_fs s) P = Some d -> d = []) -> open_guard s P fl = false.
Proof.
  intros s P fl Hn He. unfold open_guard. rewrite Hn. cbn [orb].
  destruct (fs_lookup (gs_fs s) P) as [d|] eqn:El; [rewrite (He d ltac:(first [exact El | reflexivity]))|];
    destruct (open_word fl =? 0), (open_appendb fl); reflexivity.
Qed.

(** After a successful open: the new fd's entry, the only fd on the name. *)
Lemma mo_opened : forall s0 s2 s3 P fl,
  gs_fds s2 = gs_fds s0 -> fd_names_path (gs_fds s0) P = false ->
  fd_lookup (gs_fds s2) (alloc_fd (gs_fds s2)) = None ->
  s3 = open_ghost P fl (bv_unsigned (alloc_fd (gs_fds s2))) s2 ->
  gfd s3 (bv_unsigned (alloc_fd (gs_fds s0))) = Some (open_entry P fl)
  /\ only_fd (gs_fds s3) (bv_unsigned (alloc_fd (gs_fds s0))) P = true
  /\ gs_fds s3 = fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) (open_entry P fl)
  /\ gs_fs s3 = open_fs (gs_fs s2) P fl.
Proof.
  intros s0 s2 s3 P fl Ef Hn Hlk ->. unfold gfd, only_fd, open_ghost. cbn [gs_fds gs_fs set_ghost].
  rewrite Ef in *. rewrite Z_to_bv_bv_unsigned.
  rewrite GzGhost.fd_lookup_insert, GzGhost.bv_eqb_refl64. split; [reflexivity|].
  rewrite md_remove_insert by exact Hlk. rewrite Hn. split; [reflexivity|]. split; reflexivity.
Qed.

Lemma mo_fe_at0 : forall E P, fe_file E = Some (P, wz 0) -> fe_at E (wz 0) = E.
Proof. intros E P H. destruct E; cbn [fe_file fe_at] in *; try discriminate H; injection H as -> ->; reflexivity. Qed.

End WithCeiling.

(* ------------------------------------------------------------------------- *)
(* The row                                                                   *)
(* ------------------------------------------------------------------------- *)

Section Open.
Context {CE__ : Ceiling}.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).
Local Notation G := (gzst gptr DS IS).
Local Notation h_own := (h_own dblocks iblocks dsinv obound).
Local Notation h_ok := (h_ok dsinv obound).
Local Notation hblk := (hblk dblocks iblocks).

Lemma mo_gbind : forall {A B} (m : Monad.M GSt A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q1 Q,
  mspec P m Q1 -> (forall a, mspec (Q1 a) (f a) Q) -> mspec P (gbind gops m f) Q.
Proof.
  intros A B m f P Q1 Q H1 H2. change (gbind gops m f) with (mbind m f). eapply mspec_bind; [exact H1| exact H2].
Qed.

Lemma mo_gret : forall {A} (a : A) (P : @assn GSt) (Q : A -> @assn GSt),
  (forall s mo, P s mo -> Q a s mo) -> mspec P (gret gops a) Q.
Proof. intros A a P Q H. change (gret gops a) with (@mret GSt A a). apply mspec_ret. exact H. Qed.

Lemma mo_gbind_ret : forall {A B} (a : A) (f : A -> Monad.M GSt B) (P : @assn GSt) Q,
  mspec P (f a) Q -> mspec P (gbind gops (gret gops a) f) Q.
Proof.
  intros A B a f P Q H. apply (mo_gbind (gret gops a) f P (fun x s mo => x = a /\ P s mo) Q).
  - apply mo_gret. intros s mo HP. split; [reflexivity| exact HP].
  - intros x. apply mspec_pointwise. intros s mo [-> HP]. eapply mspec_pre; [exact H|]. intros s' mo' [-> ->]. exact HP.
Qed.

(** musl's open at gz_open's flags, then fcntl for 'e': the fd lps allocates and the ghost [open_ghost] makes, or
    an errno and the state as it was. *)
Lemma mo_c_open : forall X path md ce ex nb s1,
  md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  name_okb (bytes_of path) = true -> open_guard s1 (bytes_of path) (gz_oflag md ce ex nb) = false ->
  3 <= bv_unsigned (alloc_fd (gs_fds s1)) <= 4096 ->
  mspec (fun s mo => s = s1 /\ own_g X s mo) (c_open gops path (gz_oflag md ce ex nb) 438)
        (fun r s mo => own_g X s mo
           /\ ((r = inl (bv_unsigned (alloc_fd (gs_fds s1))) /\ open_okb s1 (bytes_of path) (gz_oflag md ce ex nb) = true
                /\ fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) = None
                /\ s = open_ghost (bytes_of path) (gz_oflag md ce ex nb) (bv_unsigned (alloc_fd (gs_fds s1))) s1)
               \/ ((exists e, r = inr e) /\ s = s1))).
Proof.
  intros X path md ce ex nb s1 Hmd Hn Hg Ha. unfold c_open.
  assert (EL : Z.lor (gz_oflag md ce ex nb) O_LARGEFILE = gz_oflag md ce ex nb) by apply mo_lor_lf.
  assert (Hsys : forall mode, mspec (fun s mo => s = s1 /\ own_g X s mo) (g_sys_open path (gz_oflag md ce ex nb) mode)
     (fun v s mo => own_g X s mo
        /\ ((v = bv_unsigned (alloc_fd (gs_fds s1)) /\ open_okb s1 (bytes_of path) (gz_oflag md ce ex nb) = true
             /\ fd_lookup (gs_fds s1) (alloc_fd (gs_fds s1)) = None
             /\ s = open_ghost (bytes_of path) (gz_oflag md ce ex nb) v s1)
            \/ (- 4095 <= v < 0 /\ s = s1)))).
  { intros mode. pose proof (g_sys_open_spec X path (gz_oflag md ce ex nb) mode s1 Hn) as H. rewrite EL in H.
    exact (H (mo_word_ok md ce ex nb Hmd) Hg Ha). }
  eapply mo_gbind; [apply Hsys|].
  intros v. apply mspec_pointwise. intros s2 mo2 (Ho & [(Ev & Hok & Hlk & Es) | (Hv & Es)]).
  - assert (Hr : fd_rangeb v = true)
      by (unfold fd_rangeb; rewrite Ev; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
    eapply mo_gbind with (Q1 := fun _ s mo => s = s2 /\ own_g X s mo).
    + destruct ((0 <=? v) && negb (Z.land (gz_oflag md ce ex nb) O_CLOEXEC =? 0)).
      * eapply mo_gbind;
          [eapply mspec_pre; [apply (g_sys_fcntl_spec_s X v FD_CLOEXEC s2 Hr)| intros s mo [-> ->]; split; [reflexivity| exact Ho]]|].
        intros w. apply mo_gret. intros s mo H. exact H.
      * apply mo_gret. intros s mo [-> ->]. split; [reflexivity| exact Ho].
    + intros u. apply mo_gret. intros s mo [-> Ho']. split; [exact Ho'|]. left.
      replace (sys_failed v) with false
        by (unfold sys_failed; symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
      split; [rewrite Ev; reflexivity|]. split; [exact Hok|]. split; [exact Hlk|]. rewrite Es, Ev. reflexivity.
  - eapply mo_gbind with (Q1 := fun _ s mo => s = s2 /\ own_g X s mo).
    + replace (0 <=? v) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb].
      apply mo_gret. intros s mo [-> ->]. split; [reflexivity| exact Ho].
    + intros u. apply mo_gret. intros s mo [-> Ho']. split; [exact Ho'|]. right.
      replace (sys_failed v) with true
        by (unfold sys_failed; symmetry; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
      split; [eexists; reflexivity| exact Es].
Qed.

(** lseek(fd, 0, SEEK_CUR or SEEK_END) on the fresh fd of an empty file: 0, the entry as it was. *)
Lemma mo_lseek0 : forall X s fd E P whence,
  fd_rangeb fd = true -> gfd s fd = Some E -> fe_file E = Some (P, wz 0) -> fs_lookup (gs_fs s) P = Some [] ->
  (is_wfd s fd = true -> wr_roomb s fd 0 = true) -> whence = SEEK_CUR \/ whence = SEEK_END ->
  mspec (fun s' mo => s' = s /\ own_g X s' mo) (c_lseek gops fd 0 whence)
        (fun r s' mo => own_g X s' mo /\ r = inl 0 /\ s' = ml_moved s fd E).
Proof.
  intros X s fd E P whence Hr HE Hf Hd Hw Hwh. unfold c_lseek.
  pose proof (ml_seek_ghost s fd E P (wz 0) [] whence 0 HE Hf Hd) as Esk.
  replace (lseek_base (wz whence) (wz 0) (len_word [])) with (Some (wz 0)) in Esk
    by (destruct Hwh as [-> | ->]; reflexivity).
  replace (lseek_dest (wz 0) (wz 0)) with (Some (wz 0)) in Esk by reflexivity.
  cbv beta iota in Esk. rewrite (mo_fe_at0 E P Hf) in Esk.
  assert (Hok : lseek_okb s fd 0 whence = true).
  { unfold lseek_okb. rewrite Hr, Esk. cbn [andb].
    destruct (is_wfd s fd) eqn:Ew; [|reflexivity]. cbn [negb orb].
    fold (ml_moved s fd E). rewrite (proj1 (ml_moved_same s fd E HE)). exact (Hw eq_refl). }
  eapply mo_gbind.
  { eapply mspec_pre; [apply (g_sys_lseek_spec X fd 0 whence s)|].
    intros s' mo [-> H]. split; [reflexivity| split; [exact H| exact Hok]]. }
  intros v. apply mspec_pointwise. intros s' mo (Ho & Hres). unfold lseek_res_g in Hres. rewrite Esk in Hres.
  destruct Hres as [-> ->]. apply mo_gret. intros s'' mo' [-> ->].
  split; [exact Ho|]. split; reflexivity.
Qed.

(** gz_open's start offset on a read handle: lseek(fd, 0, SEEK_CUR) = 0, the handle's start 0. *)
Lemma mo_start_rd : forall X s fd E P (g : G) {B} (K : G -> Monad.M GSt B) Q,
  fd_rangeb fd = true -> gfd s fd = Some E -> fe_file E = Some (P, wz 0) -> fs_lookup (gs_fs s) P = Some [] ->
  is_wfd s fd = false ->
  mspec (fun s' mo => s' = ml_moved s fd E /\ own_g X s' mo) (K (set_start 0 g)) Q ->
  mspec (fun s' mo => s' = s /\ own_g X s' mo)
        (gbind gops (gbind gops (c_lseek gops fd 0 SEEK_CUR)
                       (fun r => gret gops (set_start (match r with inl o => o | inr _ => 0 end) g))) K) Q.
Proof.
  intros X s fd E P g B K Q Hr HE Hf Hd Hw HK.
  eapply mo_gbind with (Q1 := fun g2 s' mo => g2 = set_start 0 g /\ s' = ml_moved s fd E /\ own_g X s' mo).
  - eapply mo_gbind.
    { apply (mo_lseek0 X s fd E P SEEK_CUR Hr HE Hf Hd); [intros H; rewrite Hw in H; discriminate H| left; reflexivity]. }
    intros r. apply mspec_pointwise. intros s1 mo1 (Ho & -> & ->). apply mo_gret. intros s' mo' [-> ->].
    split; [reflexivity|]. split; [reflexivity| exact Ho].
  - intros g2. apply mspec_pointwise. intros s1 mo1 (-> & -> & Ho).
    eapply mspec_pre; [exact HK|]. intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(** gz_open's append: lseek(fd, 0, SEEK_END) = 0 on the empty file, then the handle writes. *)
Lemma mo_end_ap : forall X s fd E P (g : G) {B} (K : G -> Monad.M GSt B) Q,
  fd_rangeb fd = true -> gfd s fd = Some E -> fe_file E = Some (P, wz 0) -> fs_lookup (gs_fs s) P = Some [] ->
  wr_roomb s fd 0 = true ->
  mspec (fun s' mo => s' = ml_moved s fd E /\ own_g X s' mo) (K (set_mode GZ_WRITE g)) Q ->
  mspec (fun s' mo => s' = s /\ own_g X s' mo)
        (gbind gops (gbind gops (c_lseek gops fd 0 SEEK_END) (fun _ => gret gops (set_mode GZ_WRITE g))) K) Q.
Proof.
  intros X s fd E P g B K Q Hr HE Hf Hd Hw HK.
  eapply mo_gbind with (Q1 := fun g2 s' mo => g2 = set_mode GZ_WRITE g /\ s' = ml_moved s fd E /\ own_g X s' mo).
  - eapply mo_gbind.
    { apply (mo_lseek0 X s fd E P SEEK_END Hr HE Hf Hd); [intros _; exact Hw| right; reflexivity]. }
    intros r. apply mspec_pointwise. intros s1 mo1 (Ho & -> & ->). apply mo_gret. intros s' mo' [-> ->].
    split; [reflexivity|]. split; [reflexivity| exact Ho].
  - intros g2. apply mspec_pointwise. intros s1 mo1 (-> & -> & Ho).
    eapply mspec_pre; [exact HK|]. intros s' mo' [-> ->]. split; [reflexivity| exact Ho].
Qed.

(** gz_reset and the return: the handle's two blocks become its own, gz_reset_m's facts. *)
Lemma mo_reset_ret : forall Y (p q : gptr) (g2 : G) s0 (Q : option G -> @assn GSt),
  hblk (Some g2) = [fst p; fst q] -> msg_ok g2 ->
  (forall g4 s mo, own_k (hblk (Some (set_ain 0 (set_pos 0 g4))) ++ Y) (gs_fds s0) (gs_fs s0) s mo ->
     err_result (set_skip14 0 (set_again 0
                   (if g_mode g2 =? GZ_READ
                    then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g2))))
                    else set_reset 0 (set_past 0 (set_have 0 g2))))) Z_OK g4 ->
     msg_ok g4 -> g_msg g4 = None -> Q (Some (set_ain 0 (set_pos 0 g4))) s mo) ->
  mspec (fun s mo => s = s0 /\ own_g (fst q :: fst p :: Y) s mo) (gbind gops (gz_reset gops g2) (fun g3 => gret gops (Some g3)))
        Q.
Proof.
  intros Y p q g2 s0 Q Hb Hmo HQ.
  eapply mo_gbind.
  { eapply mspec_pre; [apply (gz_reset_m dblocks iblocks strerror vsnprintf d_init2 d_deflate d_reset d_params d_end
                                i_init2 i_inflate i_reset i_end Y g2 (gs_fds s0) (gs_fs s0) Hmo)|].
    intros s mo [-> H]. eapply own_k_perm; [| exact (own_k_intro _ _ _ H)]. rewrite Hb. cbn [app]. apply perm_swap. }
  intros g3. apply mspec_pointwise. intros s mo (Hk & g4 & Her & Hmo4 & Hmsg & ->).
  apply mo_gret. intros s' mo' [-> ->]. exact (HQ g4 s mo Hk Her Hmo4 Hmsg).
Qed.

(** gz_open's fresh handle (gz_reset clears what it has not set; 1.4: junk and again start at 0). *)
Definition mo_g0 (p q : gptr) (md fd : Z) (path : list Z) (dr lv st : Z) : G :=
  mkGz p (mkX 0 0 0) md fd (q, path) 0 GZBUFSIZE (mkBuf None []) (mkBuf None []) dr 0 LOOK 0 0 0 0 lv st 0 0 0 Z_OK
       None (mkStrm (SrcIn 0) 0 0 0 ZNone).

(** gz_reset's fields on a fresh handle (gzlib.c 1.4 l.69-84, MApi's [gz_reset_m]). *)
Definition mo_rs (md : Z) (g : G) : G :=
  set_skip14 0 (set_again 0 (if md =? GZ_READ then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))
                             else set_reset 0 (set_past 0 (set_have 0 g)))).

(** The record's projections over its setters. *)
Local Ltac gzsimp :=
  cbn [g_self g_x g_mode g_fd g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past
       g_level g_strategy g_reset g_skip g_seek g_err g_msg g_strm x_have x_next x_pos s_src s_ain s_nout s_aout s_z
       b_ptr b_data fst snd Z.eqb
       set_x set_mode set_fd set_size set_want set_in set_out set_direct set_junk set_how set_again set_start set_eof
       set_past set_level set_strategy set_reset set_skip set_seek set_skip14 set_err set_msg set_strm set_have
       set_xnext set_pos set_src set_ain set_nout set_aout set_z set_inb set_outb] in *.

Local Ltac gzok_tac He :=
  unfold gz_ok, out_live, in_int, POS_MAX, GZBUFSIZE, LOOK, GZ_READ, GZ_WRITE in *; gzsimp;
  destruct He as [-> | ->]; unfold Z_OK, Z_MEM_ERROR;
  repeat split; try lia; try assumption; try reflexivity;
  first [intros [H _]; exfalso; lia | intros H; exfalso; lia].

(** The reset fresh handle satisfies [h_ok] and [open_ok]. *)
Lemma mo_fresh_ok : forall s (g4 : G) p q md fd path dr lv st C,
  (md = GZ_READ /\ (dr = 1 \/ dr = -1) \/ md = GZ_WRITE /\ (dr = 0 \/ dr = 1)) -> -1 <= lv <= 9 -> 0 <= st <= 4 ->
  3 <= fd <= 4096 -> Forall (fun c => 0 < c < 256) path -> zlen path < 32 ->
  (md = GZ_WRITE -> wr_roomb s fd 0 = true /\ flen s fd = 0) ->
  (md = GZ_READ -> rd_emptyb s fd = true /\ rd_offb s fd = true) ->
  (forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= C) -> C < WFILE_MAX ->
  err_result (mo_rs md (mo_g0 p q md fd path dr lv st)) Z_OK g4 ->
  g_msg g4 = None ->
  h_ok s (Some (set_ain 0 (set_pos 0 g4))) C /\ open_ok (Some (set_ain 0 (set_pos 0 g4)))
  /\ g_size (set_ain 0 (set_pos 0 g4)) = 0 /\ g_seek (set_ain 0 (set_pos 0 g4)) = 0
  /\ g_fd (set_ain 0 (set_pos 0 g4)) = fd.
Proof.
  ltac2:(KReplay.run1z (kr_t_MOpen ()) [] "#-vxp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2g011_g012ng014<S10p,2DSp,2ISO3S11Q10Q10g000PS12Q12g0000S13Q12O1Q!s9$Q!s?'90S14g008US15g003mS16Q12f6g00;gS17O3Q14Q!s;%3g00BES18g00@QS19O1O3S1:!sE-@3S1;Q!s@%O2O2Q15Q!sx,=6S1<!sx3CmS1=O3S1>Q1:O2!s\&g00?WS1?Q!su&f3O2Q1?f3Q!tM$BcS1@g00CHS1AQ1A!tA%1S1B!s,%C!tK+?Q1=!sc/Q1BO1S1D!sG/8Q1@!sh+Ef8!sT%8!s?$A!s%@!sr$F!s_%GO1!s/%H!s/%O1S1IO1S1JO2O2g015JS1K!wE'5g015kS1LQ1=f0O2Q1Lf0!t@$HO1O2S1MO2i201cpB0120S1Nf8O3Q1Lg016GS1OQ12f9O2!sY$GO1S1PO2!vu&<Q!w,%5Q16g00GhS1Qg017SS1RfAf<Q1=O3g00XNS1SO3!s\%g018eS1TfAf<O2!sI$O2pB1000!s}&=Q!x~%!xA%Qg01:3S1UfBf=O2Q!sp+Qg01;FS1V!s?-!sp,1!t<+<WS1WQ!{#/f0O4!tG$!sJ+=eS1X!sG,g01?2S1Y!s\11O4O3!s^1@@S1Z!sL12!t&+?p,6oboundf3O1f<!tk'!s+/i211gpB1121Q1Lf9g01ANS1[!x7$Ba!t%0g01D8S1\f@g01EJS1]fBfAf@f?f>f=f<f;O8!s^$F\S1^fCO6g01GhS1_!x{'!s/,g004GS1`g01HB!~&$!}o%O2S1aO1S1bQ1b!wI'1fGg01HbS1c!vf2g01J1S1d!vG2g01K@S1e!v82Q1\fDQ1]fFfEfDfC!u5'O8O2S1fO5!s$$!xh%!}q'1Q1^!w7'!t#$LPS1gO3O2S1h!sM,!y_%S1i!s6'g01McS1jg0!|/$k!tY0Q1fO4!#3B&O2i224msg'!{i$!s6$34err!s6%3O2i245have!s7%!tA%bg01P<S1l!uZ1EO4g00LAS1mQ!vg%n!uG$g01QIS1o!sQ,p,5dsinvp,5ISI__!yC,Gg006:S1pQ11g01RWS1q!u52=g01SfS1r!s>3fFO5O5S1sO2S1tf=O8!tK%U5S1u!sS2tO4!#66'Q!|12Q1s!{-+!sI+Z!sI<!{u&VIS1v!sK5fB!w0'!{i'f0!zN2Q!z/2IQ!z&4Q!y}4Q!yx8FQ1]fHfG!y|/!yx%w!yx0!yT%!yG+Q1jQ!y=4w!y=/!y5'!y,'!u6?J!u6X3Q1\fGQ1]fI!u81!u6%x!u66>!u6&3!u68x!u6=!{+%Q!{#3IO4Q!zr&Q!zmIKQ!zh$Q!zc5Q!z^6J!z^%yO2S1zfA!z^$Q!zY4z!zY@y!zYEy!zY0Q!zT4yO4fF!zT=!x;1L!x;X5Q1\fIQ1]fKfJ!x?/!x;%{!x;6!x8$5!u/-f5!xE8{!xE7!u/6M!u/F2!u/46Q1\fJQ1]fL!u11!u/%|!#7N72!#7N-2Q!#7I$!sE,6!uK/6!uK8|!uK5!zb:M!zbTO!zbPN!zb%}O2S1~fE!zb:~!zb@}!zbE}!zbB}O4fJ!zb7!xP-O!xPF4!xP48Q1\fLQ1]fNfM!xT/!xP$20!xP84!xP/4!xP48!xP/8!xP720!xP/!u:,P!u:41!u:45!u:49Q1\fMQ1]fO!u<1!u:%1!u:85!u:/5!u:49!u:/9!u:81!u:,!z\:Q!z\TS!z\PR!z\$22O2S23fI!z\923!z\?22!z\D!sI-!z\822O4fN!z\7!xB$R!xB43!xB47!xB4;Q1\fOQ1]fQfP!xF/O8O2!x?'g01WUS24!vP$!t324!t348!t34<Q1\fPQ1]fR!t51!yO%!t4%5!t+$5!y10^!y1/!#EY$26!sH,=!yS/=!#597\fQQ1]fS!tH1!uS$!yl&S27!yo<1!yoTW!yoP!w$$S2!u|$9fM!yo:9!yo@8!yoE8!yoB8O4fR!yo3!#MD&52g4pB0125!wd08!wd/8!~64<!wa/<!~685!~6/5Q26Q27!wN9!z346!z34:!z34>Q1\fRQ1]fT!xm1!{@-!xL~1=!u+47!u+4;!u+4?Q1\fSQ1]fU!u-1!u+-!yJ$:O2S2;!yJ<;!yJ@:!yJE:!yJB:!yJ7f0!xp,;!y7/;!y74@!y7/@!}r:TQ1]fV!v%1!}r/!yEJ9!w?4=!w?4AQ1\fUQ1]fW!t@1!yE6Q!s%$!vY%Qg00FmS2<f1!#[3$S!vu,Qf!#Y3-f1!s3$S2=O2S2>!#Y,&5Q2=!sG&0!#YH%!s5%Q2<f2f1!sz&!sU%S2?Q2>!sF,3f2!sF0g00Xn!tX%f0n20010!s#$12!s-%0i262b!#Cr$6i272b1!s2$7!uK&2?pB1126!s+$7f0g00GKS2@Q1EfVO2S2Ag01X3S2BfVg01XPS2C!#_3&!#_L$2DQ1PO2S2EO2S2Fg00YoS2G!u%'A!v/-Q2F!s4&!#^w%!s='@!vj0?!u|%S2H!vQ'?!sF'!sU'!vE5IQ2H!sF,!vE6YO!vEA81m!v8$8i291n!s1$9!tw&2I!v=$8!s+$9f0Q1EfWp-0!#eP$6\S2Jg00ZJS2KO1Q13Q2KO1g00_hS2LQ1!uD&Mg00`FS2NQ12!sE$`dS2Og00aHS2P!s;'b3S2Qg00bRS2RQ2Rg00c2S2Sg00k;S2TQ!sQ&Q2QQ!sG$Q!sB$d6S2U!sB;ZS2V!tz%fOS2W!uL$EO2g00j1S2Xg00eES2Y!s>$9O2S2ZO4g00g2S2[O7S2\g00k_S2]!t/7f3O6S2^O7S2_Q1mQ2RO1Q2\O8g00gR!sX,SO2S2`g00h4f0f2g00HHS2a!zF$S!xJ'g00hff0!x++dg00iR!tg$=f1O3O4S2bi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x!{^%=i2>4__p!s4%>!x3%!zH$?Q1E!y6$!ws$c!s7&1!#;d,12=!s+$>f!zQ$XQ1JO2fXfOO3i2?7__arith!tC$?O3i2@1H!s3$@!{V4B!{V0L!{V'd!{V'L!{V1B!{V6eQ2d!sF,!{V51Xm!{V?!{Q%!{L1e!{L1fWQ2Eg01YMS2fQ!~E&Q1LQ1=Q2DO2S2g!#kZ$!s?0!~d$h!tt'i!}x+!s\,jg010HS2kg01Z5S2l!t&%f1O3pB!}B%A2Ha!tj$AQ2jQ2k!sf'E!wT0Af1Q2ag01ZYS2mg01[!t4+O2Q2geO1S2nQ2i!xT&2JQ!}W/Q2MQ!}C&Q2O!{A7Q!|}9Q2^Q!|{9Q!|v$Q2ZQ2XQ!|w&JO2O4Q2[O7O7S2o!|1,!shAg01[`S2pg01\GS2q!s<$!sx$!vd%rg01\jS2sQ1GO!|$$!t2%8Q2`Q2b!|&%!{v%!{m%!{e%!{]2f1Q1?f0!tt%2S2t!z:$!w/3!{]/Q1Ef[O2f[fRO3!{R%i2B6__sat4!s6$Bi2C!s6%!sF%C!s<%!sT&@O4!s0'!~Q'1]HS2ufUO!#;v&veQ2vQ1!#@_+fWQ!#tn0TQ18!#tJ%S2w!s;,!#t_8WQ!#tZ0T!#?q$2w!sM+!#D;G\!#D;_<!#?z3@!#?z3DQ1\fXQ1]fZfYfX!#@$+!#D;2xO2S2yfR!#D;9y!#D;?x!#D;Dx!#D;AxO4fW!#D;+fP!w3,X!wq2U!wq/z!s;,!wq9Y!sd2V!sd/{!s;,!sd,!x-M^!x-`>!x-4B!x-4FQ1\fZQ1]f\f[!x2/!x-3|O2S2}fT!x-:}!x-@|!x-E|!x-B|O4fY!x-,S2~!#VU%2f[!wH%24!s_$7!s+$!s?$0!#z%,Q1QQ1Rfbf]!t5&!#yr'Q1Tfbf]O!#ym0S3!t,'1!#yp0Q1Ufcf^O!#G^-Q1V!s:-!si,1!y,,K!#Jk-K!#Jk92Q1]faf`f2f^f!wY&!#U_/3!#JnJD!xj4H!xj4LQ1\f3Q1]fbfaf3f_!tC'!#Jn3S3!{G-^!{G-3!s;-!{GWf!{G`F!u[4J!u[4NQ1\f5Q1]fdfcf5!v|$!u_$!{G235O2S36f\!{G936!{G?35!{GD!sI-!{G835O4fa!{G-37!y\%i2D4Hms!#~N$Di2E2Hh!s2$Ei2F2HR!s2$Fi2G2HW!s2$Gi2H2mdpB01!#K#%!{|%<O3S38!{t0af\!{t7af\!{t+S39!#AH&!sp+7O3S3:!{x0!|O&!{x0!s:,O2S3;!sm'!yI'J!t0$S3<!s6,!{{7!t@$]f`f_Q17!{{'fY!#SjUC!yE4G!yE4K!t@,af`Q17!}?2!#Sl0!uA']!{y/=!s;,!{y-24!#JV$Q!#TF%!|,~!|,Pg01^[S3>!st3g01_mS3?!t45QQ11f0g01a>S3@!sF2!uh%g01bNS3A!sC0g01c]S3Bg01diS3C!t@6f8S3D!t@5e!sQ6gHS3E!uB1dg01hV!sX$!#eM$S3FQ17fag01icS3G!$-Q,fcf`O4S3H!st%jCS3Ig01kT!sJ$mQ10O1Q2J!$-}$3S3JQ3Jf_Q1=Q3B!t0+Q1=f^f]!s6-^Q1ng01lcS3K!up0n3S3LQ1=O1!sT+g01oC!sK,O2S3MO7S3NOK!#4@$O!#4I&Pg020QS3Q!v943OO5n!#MA&20101!sX%R!#50-!t%$T!#50;T!#50?S!#50DS!#50AS!#500i2I1bpB012Ig007YS3U!#SN$JRS3V!#3g%2S3W!z%$!|q'N!x@&X!s6,!#3443R!~q'!t-%f2Q1Sg021bS3YQ17O1O!#kb,M!sy&Z!s6,!sy6!|$4Q!{{6!{n:Q!{i2Q3BQ!{_5Q!{ZHQ!{U3cQ!{E%`Q!{@1bf_O4S3[!sZ$IQ!zy%^!zy6]f\!zy2Q!z;'!s$-!#6b&!wl$Q!w\&!#6nGG!#4-3K!#4-3O!w#J!#3|%!w/~!w/=e!w/&b!w/2dfa!{`$!w+,`!w+6_!wB%!w+7S3\!}Z']Q!~<7\!~<7O!#9z-!{N-Q!{I-!wfH!#AuH!{gJP!ti4Q24!tT$n!$$&&!#;9Gh!#;9_!$$v4L!uI4P!~2~!~2cf!z%&c!z%2efbO4S3!}|%!z+'aQ!z+5`!#:C$1!~2A!s$,2S3_f^!#8h9_!#8h/=!#6,%`Q15Q3`!#63%cfc!#8%$S3aO!$0r&8!#6c+O!s\&bQ3b!s9&P!s9&cf1Q3c!#Nv&=!#Nv/!sG$di2J1h!sx$JS3eQ2a!sP%O2S3ffQf0O6!sC$@f0O1S3gQ3g!#ap,2!s-$!s'$Q3b!t514Q3dQ3dO2S3h!zZMj!zZ_!{o$!z[2N!z[41!z[~!z[ch!z[&e!z[2gfd!#5^1cQ!zX5b!zn%!zXOif`!zX:i!zX%!zJ2efeO!#x=-12E!yS%!x_$`Q3`O2S3jf7!y`'7O2S3kO1!#L9/ifd!#L93!s:,!#[A+!sS$jfe!sS4!s:/!yqKk!yqsO!x@8!yr~!yrai!yr&f!yr2hfe!yr2d!yr6cfb!yrSlfa!yr:l!yr8fff!yr,!#\i%!xp$lfg!xp4mfh!s:&S3mQ2G!xsJn!xssR!xs~!xsvl!xs&i!xs2kfhO4S3n!xv0g!xv6ffe!xvOS3oO2S3pfd!xy:pO4S3q!x|6ifiO3S3rO2S3sO2S3tO2g022DS3u!xXI3ofdg023XS3vQ3`O1S3wg011@S3x!$Oj,6g0241S3yQ!#PM&3Lf0O1O3i2K3offpB012KS3zO2S3{f0Q3fO1S3|!#<x%@S3}Q3v!#=Z&!$\},Q!$\x1Q3oO4S3~O!$\|$O1!tT/Q3yg025AS40!sh>!zvlT!zv~!zvvn!zv&k!zv2mfjO4S41!zv0i!zv6h!{4%!zvL42O4S43O3!x|+!xu%O2S44!#_N$eg026NS45!xS5eQ38Q3xQ15g027a!x2zS!x2~!x2vm!x2&j!x22lfiO4S46!x20h!x26gff!x2Q7O4S48Q15Q3wQ3wQ1?g0296S49g029SS4:!w`zU!w`~!w`vo!w`&l!w`2nfkO4S4;!w`0j!w`6i!wv%!w`IS4<O5S4=O4S4>Q1=!#j#$!$D_/!wy${!|M%:aS4!vE2!xG%@!sF%<4!sC7A!xd&!#7<$!xW34!$M<&S4B!#jS+!#9r&!ue%O3S4CO2S4D!#?z&O2O2p-0!$+b2g00lcS4E!$'>%!$+lA!$'h?!$+L$!$sv$!s%+!$sQ$@!$s],@!$t?,4F!$sU&!s$/S4GO1S4HO2S4Ig00ehS4J!t-1!st2A!t=34FO1S4KO1S4L!t19MO1S4NO2S4O!$,@%!$-G+!$7}82O6S4P!$,fA!$,`$!w~%HQ4NO3f1!$,O,>f0g00okS4Qf1O2S4R!$,H$S4S!#=$&!sd%g02=GS4T!|F2oO4S4U!#qc$4VQ15Q!#3%%!#=Y'W!yg7W!yF&XO1S4Y!#>/943!#=r,?Q49Q4>!#>Q@!{m%Z!#Ld$W!sB5!{~544!s+$@!s+$A!u01!t8@!u=$[!to&S4\O1Q!{d/4!#fv%Q4Wg02>US4]!sg7^O3O2S4_!{{0!#;V'?cS4`!w75eQ3:Q2G!#WZ'Q3BQ3BO3S4aQ!#XM'3Bg02A6S4bO3S4c!s?+fh!u$&dQ3wO2O2S4e!#P2%4!sH,!#rg&S4f!uD$d!sA,!#s?'4g!se%h!#EF+!~U2!sR-iO2S4j!#3M09!#59$O2S4kg02BBS4!$9`$!s9$mO3S4n!$$$%4o!wg$D!t3$5!$:h%3IO2Q1LQ3IQ2C!s_$8Q4LO1S4pO2S4q!tm%r!sW$?Q1=fjO2S4s!ub0SQ1^O3S4t!s90gO3S4u!s9-g02B_S4v!$%H'Sg02D3S4wO3S4x!x#%S4y!v%'6g02EFS4z!x%,O2S4{Q3MQ3MO3S4|!uP'}!v3'_!sM$!z,&6Q!sS$g02FTS4~!#9U,0O3S5!s'$1i2L1i!}[$LO2S5!$'M&53!vK$u!ty$!#cW$nO3S5!#BH%S5!vb%!%%T+!v=&0O2S56Q1M!~X&0S57!#sZ,58!vX/!#<9'!yB,59!sA3=O3S5:O2S5;!ta$x!s+$iQ4cO2S5<!t^'=!#X8$5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2g02GbS5KQ4aQ4!#_d&3BO2O3Q2GQ4hQ5Jf=Q3kQ3:e!#Y;1ofj!#R`&5L!s='V!s=0MO!%1?%85S5NQ2Kg00[6S5Og00[bS5P!sD%\K!s-%]4!v%-O!s8$US5Q!sC%^>S5RQ!s%$g00^]S5SO1O1S5TO1!t~$!sO$Q5TO2S5UO3g00_<S5VO2S5WQ!tL$Q5W!#<&&O3O3!$AjLg00cRS5X!#<@UZQ!#;>/!uO$S5Y!#:N%S5Z!sfN!v7'S5[!sf+\!#;;,!to:5\Q!u1d=O2S5]!tD+^Q5ZO7!$BxD!sb$!~q'0!#54+!s8,!{q'O!sO-!|0-!s;0!|&$_!s6,!st'O2!$C`0f0fj!%/]$212?!s+$FQ2GQ3`Q5IQ3f!{A$jQ5HQ5KQ3`Q4iQ3f!{X&oQ5GQ3wQ3xQ4nQ!#Sk+!sC$DQ5F!sZ'C!sZ$S5`!s@$rQ5EQ!$Jp$4pO2Q!$Je'!s4$!#6{$4q!$8E'5a!#;>%!$J$$!$JM$4p!$JM+!tC$!$JG0!se,!$JG$Q2nQ5a!$Iw3!#D63T!xiU5]Q2p!zt-AQ1I!|{%bO2S5c!#BL&!skAc!sk$!$I[$rQ2sQ4LO!$IK,7!yQ;!#:M+5b!v[%5b!ut$O2f0!xB-B!s+$!$HX%Q4re!wP$sQ5D!$M2\_!$L9H5]Q2XQ2Z!{w+d!$KjO!$T8%=!$T8>k!$T8$kfb!$KY&!uU$yQ5CQ14Q4tQ!#<]-T!#='$5e!s90gO3S5f!s9/!#<~,TQ4wO3S5g!#<y$fGQ5e!#pQ&^!}o3^!}A/0!t$$!s6/!s}-0!s}&h!s}%i2M1e!us$MS5iQ5K!#;7&^!s{1!s7$g!s72!s},!s4$!s~$jO2O2!#lL&^O2O3fU!#s,0Q5f!u>'gQ5ig02H<S5k!so'g!tG3g!vG&l!s:0!tJ/g!tJ&mO2S5nO2Q5KQ5lQ5n!tV'gO2O3!tX5!#tY/1000!s'$!x6$}Q5BQ3`Q2a!#@E$O2S5oi2N2_H!sf$NQ2GQ53Q5A!#4<%52!#4<155Q5@Q4u!tR$bQ1nO2S5p!sc-8Q5?g02H!zp%7O2!s<$;Q5>!u6$9Q5:!u6'!#9P&!#5[$5=Q3`!y{,5gQ!#?_&!y;55h!sC+!xT'q!vU'=!t#$@!$e-+O1S5rO3S5s!#Q}5Q!#Qxf5]!#:S+5rO2S5t!#P%2!#OfH5s!#O[2Q5<f1O2S5u!}E%i2O1!#t'$OQ5j!u|+e!zMA!v;+;!%H+$5vQ!v1%w!v1{!v'&vO2S5xQ4JQ!v1\w!v11Q!v$'!u{'m!u{=!{p:3fO4!s$?!{4&!vQ%4U!$E-$5y!#G|-g02I7S5z!#P:55{Q3BO!$:6,5{Q4b!s7-g02JDS5|!sb7}!#?V%~Q4Y!#4y$!#IB/5}!#@305~!s?-!#@#-Q15Q4\!u$2KTS60!tD66!#@t$!sq&6!#@r/Q!#Sp/!$9}4!sg%2!#Jc%O!%KO%Q49g02LaS63!sX52O4S64O1Q1jQ64O1O2Q!#P^%W!sP5O2!$e_&!uI$_Q!#Pg-4^!#=@$4^!#=@%!#M:'!$>'3!tv%5!vn1g02MoS66!sQ77!#7W167!#7W$68!s:0!#7W,67!#7W$69!x$,!#V]$4{g02O<S6:!t5/3O3S6;Q3M!uX0Y!#Po6!s_1ZO3Q50!#kb%L!#=c&Q15Q68!tZ$!$6a4!#a1$n!t8/!#Pf$57g02PGS6<Q10g02QUS6=!v-5O2!{#&!vX,RbS6>!vX7?!zb/!v8%?!y4%!v1$69!{p+Q!zM4!tu$!#H~0Q!|t42O4!|`$!up,!ta&T0S6@!ta5!tK&!s$?!#3G%g02U?S6A!#Zj65KQ5yQ4VQ3k!#?m-g!#J~3g!uv,g02VRS6B!tb5f9Q4g!#7H&!sg%!v/$!sQ2!#kb~!#kb~!#kbl!#kN10Q!#kNaO5O4i2P2dr!|M$PS6CQ14Q5eQ5f!#3c&!#3H$=O2S6D!$qD&!#]O&1@Q4KO1S6EO1S6FO2S6GO2S6HO2S6I!sh&6D!#MU&mO2S6JO2S6K!t++g02WdS6L!s{-AQ!sv%MO1S6NO2S6OO1S6P!tT&Q!su&6OO2S6RO2S6S!t{,6LQ6GO1S6TQ4!tU$UQ1LQ4HQ!th%VO2S6W!sU-TflO2Q1Lfl!sH$O2S6X!u+$I!uw-8Q1FO1S6YQ5bO2S6ZQ1?Q5b!#NX&!s%;@!u?&[!#j[76\O2S6]O2S6^!t_/!#WL,6_!w8$!{y&!u8%`O2S6a!sW1!v6$bQ!w>%c!w>-!wu1!tW$2S6dO2S6eO2S6!xT$!sX%!s^+!v4%iO2S6gQ1Lfi!tG&hO2S6i!sK0!s9$jQ1Lfh!sK&kO2S6l!s|-!t0$!#e?%!s]'U!w8%U!w8+m!u%,2!sz$n!s4$!y<'6n!#<e+4HQ4HO3S6oO1S6pQ6J!#U#%6qO2S6rQ!#f+-1OQ!#Q;$1!%]w$6sQ4lQ1!#]f$2XAS6tQ4GQ4!u1$u!w/+2D!$IG,000!w#&v!${m'6w!th&3wQ14Q6o!t>'!#4k&=O3S6x!uS%y!#8-&!tK,Q6u!{S'9O1!t;8zO3S6{!t>'|!t>$!#d'$Nfk!#9v%L!uW%f!w;$}!${v$6c!tD%~O2!s$Of!$bc%fU!#Q}$70!#Q?0!{w'!wZ%!}#%!|V2n!xD%n!xD'71!s]-!{H$!zu%!y//!z98kO2S7!sr$k!yl%73O2S74!sK0jO2S75Q1Lfj!sK&6O2S77Q!z9A!%i~'!ts'8!sQ$!z--!yY%!xP%!w>2m!w>2mO2S79!w>07:O2!s$O!#Np%7;Q2G!w%E!t?$<Q1Lfm!uk&=O2S7>!sQ$!w/L!vC&i!sJ3!vI%!s8&!v0IlO3S7?Q!v3/lO2!%6x$7@!v3$S7AO2S7BO2S7CO2S7DO2S7EO2S7FO2S7!u=$HO2S7IO2S7JO2S7KO2S7LO2S7MO2S7NO2S7OO2S7!s~$QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7W!#Sl$6DQ6H!#O4D!#\QD!#eJ'!#^k;6D!#^S&S7XQ2aQ2mg02XbO2S7YO4S7Z!t_$KQ7W!th'JQ7X!tkfg02YHQ!#`l$5]!#`g'!tx=J!tx,[O4S7\!t_$SQ7V!s/$QQ6R!#dr%6!w;$]!#du+6N!#du'6!wR$^!#4K%7_!s/'`!#d{/6N!#d{2S7a!sH&6R!#Q},AS7bQ2nQ7_!v1`g02YkS7c!v-$!#cz,6MO1O3S7dO2!x>JQ!#ck=7]Q7`Q7aQ!u&h!yz&7d!tbDR!tb=O4S7e!x-$WQ7U!s/$UQ6V!x7'!|t$f!x7-FO2Q6!%@S%S7g!s/'h!x+1F!x+5i!#j+/6G!#j+0S7j!v0$g!v0a!x/6E!x/%kO2S7lQ2XQ4I!vNDU!x2?!}L$mQ2GQ7>Q7T!s/$<Q7=Q7fQ7hQ7iQ!uB'!#i>~!ue%l!#i>07n!#i>HS7o!#iA/6Tf1O2S7p!wY-!#iD%S7q!#iG$q!#iG$qfh!#iG&!v;7!uym!%9LKQ2pQ7k!uy+r!uyKs!tj'!%8o%!#;Z$t!uy7u!%8u'q!uyCO4S7v!#<~%7SQ!#7e%^Q7R!s/$ZQ6]!{Ia!#aF$6Y!#4?%c!{3DZ!{3'!#3sac!%>?+6\!%>?'!tF=]!tF'O4S7w!ut$aQ7Q!s/$_Q6`!yC5!~Zb!{s$!#}2'!tg=_!~<Dx!ts$cQ7P!s/$bQ6H!t|z!#9FDb!t|Dy!ts$fQ7O!#>`&eQ7X!sC&z!uA'NQ!sO&cQ7M!s2&77Q7L!s/$5Q76!}to!#zTV[!#4{/Q2^!#iY,!#50L{!%Ln0!#YY$!%Ls&Q!#598|!#59$nQ1CO2fnfj!#59~!#59+!%HXeC!%HX,!vK,!#5ZK}!%G\4!&9R$!#5^8~!#5^%!vs&n!vKCO4S80!z3$iQ7K!s/$gQ6h!vb~!vb&5d!yUZ81!yU,56!yI=82!yI%mQ1DO2fmfi!yI~!yIqD!yI`83!yI5D!yI=84!yI&=fm!vFCO4S85!#4Q&JQ!#5-+IQ!#4u$3`Q7H!$1w%6cQ7G!sJ'nQ7F!#5R%2h!#5R'86!s:$KQ7EQ!#Ks%rQ7D!sX&6qQ86Q6p!#w^\g02ZN!#5>T4IQ4J!#E\+O6!#wnQ6oQ4Q!w1%!#{&36J!$,j$!#w}%000O4S87!ui$wQ7CQ3w!#~r%6vO2!sH%S88!sF$|Q7BQ6y!sF'zO2S89!sI%Q2GQ7?Q7Afc!s1$@Q6c!{#Z!#CRD!ze&P!ze+S8:!vA+8:!zfCS8;!sf$Lf0!%Zc&f1!s0$!z]/S8<f0Q79fc!vM'Q7yO4O4S8=!#z^+S8>O4!s$EQ1!#]x<!#YVp!#Zk&Q1!#wW%1^!#\{&8?Q7GO!#[|EefV!$$p1!#`K'gO3S8@!$$}+!#\H@!uQz5vO2S8AQ1LQ5v!#Hd$8BO2S8C!uW$S8DO2S8EO2S8FO2S8!s:$HO2S8IO2S8JO2S8KO2S8LO2S8MO2S8NO2S8OO2S8PO2S8QO2S8RO2S8SO2!#Hq&KQ8S!#3,&SQ8RQ!#Ru'8QQ!#OV'8PQ!#IU'8O!#IU+8NQ!#Fb'8MQ!#Dp'8L!#4v+8KQ!#Bm'8!#56'cQ8I!#Bm+8HQ!#;x'8GQ!#5f'8F!sn-E!#5f+8D!#5f%!v<$!s/$AQ8B!#F+yx!#F+B8A!#F+B8TQ!|c~!|cbg!|c&g!|c+U!|c[!$/X'1!$/X/!t=+1!&'q8!$pn~!$pnq1=!$pnq4HfkQ!$pZ$5b!#zD$!#o{,!s%2!$p`S8VO4S8WO1S8X!xU%8X!xU&!w\063Q!sL%YO2Q1?Q8Y!$/{9!sw%ZO2S8[!sl16Pg02[2S8\!sq&]!sq&]Q6O!sQ2TQ!$aX2!s~%!#8-%8^!tr46T!$0b3!sY%_!sY&_!uM78Z!sD&Z!sw5YQ!$_R2!sw%`!u,&`!#UG$!tR1!$652!sY%a!t4&a!u,7!$,V2!sY%!$I[%8b!u,6g02\?S8c!s^7d!s^&dQ6d!t94!$/62!sY%e!sY&e!tl6g02]NS8f!s^7!~v&8g!s^9^\S8h!s^7i!s^&i!s^9_kS8j!s^7k!s^&k!s^9a=S8l!s^7m!s^&m!vi9bLS8n!s^7o!s^&o!vi/!#z3$Z!sV5!#y}%3VQ8oQ!$pN%!#z,8!#uI%!w[+6!tK7!$S$%8p!zu7!$gy?!sf%qO3S8r!sk&rQ2E!up6cZS8s!s`/!s[$tO!{F%tQ!}x1!s^,dhS8u!s^4v!t;&v!t;'!$#G'8^!$#G$8wO1!t%$u!u5>!$3Y~!$3Yr!#8;no!#8;%!$3Y&!#8;E!$3_QS8xO4O3!#7_:xO4S8yO!$9d'!xh%!x3,Z!$Ay%S8z!$+:/!$=1&f6S8{!sz5!xy$!$'+'3V!#8$4xO4!$2w$8|!$+^<!th$!$>]-5Q8zQ14Q8!$,p&8a!$<7'!tn5Q!$>t2!ti58|!$+o<!tL4!#}D%g02gBS8}!$}6,g02g_S8~!t=2VO4O3S90!$$~0Q9!w,$P!|t&!~n%@!sa5S91!|l%9!#kX$!s$We!$=T|!%3~~!%3~~Q!%3j0!|y/!%3p`O4efi!#P^14!$RP'!uY&!$=p1!#IM:!$;C-!$:52!$is'9!y4$!t$+GO2S93O2S9!#JP$!#Ix9!#Ir%!$8k9!$8R$!$-5:!$6i-5:O2O2S95Q!$5v'96Q!$5GU!$5:L!$4y4!uaA!$4Z$!$4;:!$3z@96Q!$3KY9!#\S$!#NoK!u:B!$3+]96Q7BO2S98O2S99O2S9:O2S9;O2S9<O2S9=O2S9>O2S9?O2S9@O2S9AO2S9!s]$CO2S9DO2S9EO2S9FO2S9!y|$HO2S9IO2S9JO2S9KO2S9L!#V?-9L!#V?+9K!#V?+9J!#V?+9I!#V?+9H!#V?+9G!#V?%94Q9F!s/$2Q93!#Twy[!#TwB92!#TwB9M!#WA%9E!#WA+9D!#X1+9C!#X1+9B!#X1+9A!#X1+9@!#X1+9?!sn->!#X1+9=!#fq+9<!#fq+9;Q!#f`'9:!#f`+99Q!#cx'98Q!#cd$!y'$Q95Q!#cY'!#`v/9NO4!s$EQ15!{H~!{H/8?Q9<!}2E!#`[6!#`N-!}K~!}K48C!u%$S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^!|l0^!|l-]!|l-\!|l-[!|l-Z!|l-Y!|l-XQ!zz,W!z2-V!zz-U!zz-T!zz-S!zz-R!zz-Q!sn-P!zz-O!#`,+9<Q8TQ!z$~!z$YU!z$[!#]x~!#]x~!#]x~!#]xV;!#]xj9_O4S9`O1S9!#Y}%9a!#]x9!sL%b!#R^$9b!#M?9!sw%cO2S9!#YX2PQ8\!sl&e!sl&e!#]sF!sy%f!tm&f!#]sF!sY%!#Yy%9g!uH79c!sD&c!#]sF!sw%h!u,&h!#]sF!sY%!#Zm%9i!#]sF!sY%j!sY&j!u,7!#]n2!sY%!#[C%9k!#]nF!sY%!$\4$Q9l!tg7!#]i2!sY%!#[q%9m!sY8h!sY7!$Sj$Q9n!sY8j!sY7!#\G%9o!sY8l!sY7!#[U%9!#[U7!#]U2!sY%q!sY&q!#]UC9_!#]U-9q!#]U_!tK%!#\h%9r!#]US!sf%sO3S9t!sk&t!#]U5Q!#]P/!sV%uO!z{%uQ!}P1!sY+u!sY4!#]K%9!#]K49f!#]K$9!#]K~!#]K~!#]K~!#]KD;!#]Kj9!#]K>9xO4S9!#]K<9c!#]K&9!#]K5Q!#]F29!#]FF9!#]F'9{!#]F<9!#]F49zQ14Q9!#]F&9i!#]FN!ti59{!#]F<9!#]F9Q!#]A/Q!#]<29_!#]<$|!#]<2|O!#]<B!}m%}!|]&}!#]<~!#]<~!#]<~!#]<k;!#]<|!#F=92GQ!#[6%5Q3!$}[$2!t:$O3S9~O2O2S:0!$~X$!u5$D!%PI/hmS:1!uP-0O3S:2O3S:3i2Q1!&MI$QO2S:4!zq+!sk%:3!%rj&Q1S!%=o1QS:!|e$6DQ!%TB'38Q6D!#\p%:6Q3:!v|%51g02j;S:7!s6$!%s^&f1O3S:8!sz-LS:!&N5%S::O2S:;O2S:<O2S:=O2Q:0!u}04dO2Q:4f0!v83k!%#6&3xQ:4f1!%sc$:>O2S:!%27$N!w9&1f0O2!&sm8R2H!$[,$RQ2GQ:5Q:=!v3'Q3U!v{%Q4{Q!%U3-p-0f0Q2kQ4QQ4Q!s~$1210003001012Q1012Li2S2e!t&%SS:@g010dS:AQ!wk01O3f0O6Q4QQ3x!wL/2O2f0!$8-%R!u=%!x/%S:BQ2GQ6DQ:<Q7XQ!%IS$:;Q!%IE$:6Q::Q38Q7X!uy%!we-!uG,:@Q:AQ!%Vh/!tX0Q!x232!sD$!t]%@i2T3Hi!uQ%Ti2U2!s2&US:C!tC%!#P\01!%aX=3oO4S:D!{K%:EO1!y}$V!sT&!#G223o!%'O,!{p76;Q:2!%/;%Q!%/;,!sJ0!%/n/[O3!sY%!wC'3V!#DL3!%ij&2!|'3Q!#A+'3yQ12Q!%yw/3~O3f0Q1=i2V1xi2W5bytesn0112V!&7i$12K2012W12K!#8E%4Q:E!us&:D!#J]33oO4!%/i&4V!#BO&\Q62O!th+Q5y!#5D%!v0'50O3Q!}81!#=^&!#8_'g02kJS:F!{L-!%~^1Q3oO5eQ!'#1+ufiO1!&2h'!&Ys1ofj!wo$!&30+?Q49Q1T!%Y\$S:G!&#V'Q47O1S:HO2!&3a$LfeQ1[O2S:I!#5J$!${0&:KQ!&Z7$5L!s+$MQ7^O2S:!%4l'S:MO2fC!{n$KQ:M!%yA%:JQ!%iW,!%d}$5LQ:Lf!%E-$MQ7^f1!$iXvp!$iXE7^!$iX>!%?/&!|Z+!wB&!&Q?4oO4!wU-!%ke$!wU,Q65!wV;Q65O2Q!wF+!w<%!yb+!sm-U!sR'!sj+!%^x'!s>/L!#Pk347O4!#TP%!#Dq+!z3%lXS:N!z3/!&,[0O6eO?Q2GQ3qQ3tQ2Gg02mhS:O!us2pO4S:P!'cJ&`Q11O1S:Q!&3y%47O2!s1%f0O2S:RO3S:S!u8'2g02o<S:!#EX0!'>z$!%@`+8\!#\>2f1!w8%!&b$$:U!|n-1Q11Q:Sg007<S:VQ:Q!s7$Q!ti%!tV$f0!#?r2g030PS:!%@N2<O4!%A54<O4!#GY3!sP%v!s;6!#EX2!sP%!t77!%nw3!se${!s;6!%=w3<O4!#7V3!sP%>!sP7z!sP7@!tL7c!sP70!sP7f!s;7h!s;7j!s;7l!s;7n!vY7Z!ta76!sP7!sz7!&^|-Q!&3z?4<O4S:XO3Q!#T:2!s;$!#S4/!s8$!#:z/:XO3O7OKi2X1on10112X!#9n&10!'0A$!'M_&42!|1+1O2S:Yf0O6S:!&\+$1Q42!#CM$[!s6'=f2O3S:\Q3U!&=koV!#J]~!#J]tp!#J]%m!&+,1oflO!&C`0kQ!#Jh4j!&6-$!#JhJS:]!w2$!%JX&!~_2f0O4S:^!&ww%!#?%$^Q1<O!&ah&1S:_!%]]+!#3E2:]O4S:`!se0`!&yZ$3kO3f3!#L20!#D9$!s6$O!t+%Q:Pe!#5N$Q:ZQ:[Q!y4+!u-&!#^X&:!u-5!#6hA0!#6h,!uA'a!#?q&2Q4!#J%$S:bQ3`Q3fQ3fO4S:c!tA,49!s}6!ui$O1S:d!#W-+!~93:]!#D%%Q!#a95:]O4!#Uj/1!sN$!v^,d!tf&eO2e!uv<!t2+3Q!sO$!w0EO4!#rB%3s!#rB%3`Q3r!s2$aQ12fiO2!#HO&i2Y3Hro!s_$Yi2Z3Hr!%c[$Z!#M,1!~t%!#M,%[1a!tE$[!sQ$EfPf0f2O7i2\2E!';Y$\fGf0O6!uL$!&IvGg!&^:_!&eEn3]!|f3fO2S:gf]!&GP8:g!#BZ+!#L04:fO!&m[B!sI-!sF%v!sF5fb!%Pm+e!w$$D!s+$EQ3W!&d'-!w5Ke!w5`E!w54I!w54M!&yD+cfbQ17!'#c&f\!'#e1:hO2S:if[!v~:i!v~@h!v~Eh!v~BhO4f`!v~-i2]3H!%N{%]!s+$D!{O%!s+$F!s+$Gf\f0fOfNf7f6O:!}F&!|B<!}f,!tv+fX!':G1U!ts%2zO!#m@-fY!sM2V!sM&{O2Q!'2$0<!'2$+<Q12Q30Q31Q32Q!'-A1=O3Q34O2Q!'&F&pB1!uZ$!&[|$1!uZ$112G!u+$!'%~'!+,t$S:jQ!'%N2<!%cF$:kQ!'$y-!'$lD<!'$l'<!'$l~!'$l,<!'$l'<!'$lJ!vL$=!'$U%!&lBSf!&lBq!&ne]!&ps5!#@dWdQ3FQ1<faQ3HQ!#@S-!&~bH!#@S<2S:l!&}A::!&]18a!&|L-!zm$8!z9$Z!s%$Xf2Q3X!&iu+3eQ3ffO!#</0S:mQ:m!&j[:Z!&j[/!&jPNh!&]hr!&r,41!xi~!xi8!&qZ$<fcQ!&qFq2S:n!&qB::nO4Q!&pp&!&iO,3jf6!%x6&<O2S:oO!&7/-Rfgfb!#8F%!'7I/gfb!#Bg%!#6e+!sV$hfc!sV7hfc!#C?'!xkKi!xksM!#Lh]!xlkg!xl&d!#L=1ffc!#L=1b!x}6a!&~a$!x}Kpf_!x}:p!~h8dfdO!&hs5Rfjfe!xD7kff!xD'!&hsKl!xDsP!xD~!xDKj!xD&g!xD2iff!xD2e!xD6d!&uG$!xDGS:qO2S:rfb!xG:rO4S:s!xJ6gfgO3S:tO2S:uO2S:vO2Q!&h<HlQ:qfbQ!&g0K:qO4S:wO!&g09Q!&g'~!&g'+R!y-~!y-K!&nP$<fiQ!&n<pS:xO4S:y!&f@6:z!#Dm$eQ!&f;2:qO4eQ:j!#{M&!y7'4|!#lM+{!xR+ff!x,$S:|O1S:}!#84&`!'@&$!'@2&!s-&O3S:~!so/;!$-A&!&bz%Q49Q!&bp{S!xY~!xYK!&g#$<fjQ!&fknS;1O5S;2O4S;!|]$!&b,-S;!&PQ&;!#xQ${!wk'2fQ!%0~$;6Q!&Pv';7!sE$!#~7&:jQ:|O2S;8O2S;!%~+$5Q6DQ6D!x%%6DQ:bO2O2S;:!si';!sf'!~d$!x?3:!'^D&S;!&P[&;=Q4DO2S;>O2S;?O2S;@O2S;A!%d:$:{Q;0Q3`!#YX%4|Q3fQ5o!&1S':}!sL$~Q4|Q2a!z<3O2!sR-!#ZQ$;5Q;!&:t&;4!&:t13{Q;@g03!$_<$3zQ1=Q2aQ!&ut+!%8d$GQ;7Q;?Q;6Q!&;:-;;Q;>Q!vH%!va+9~O2Q;:!$%r':j!wG&j!#AT&3xQ;:Q:>!tW&!$%hC!sF$R!t?$=Q4D!uB'<!uB/5`!$Ov-!tq&!wZ&T!~S5S;B!#Q-$;C!xU&!#7l%W!}GzQ!}G~!}GKk!}G&h!#=&1jfg!#=&1!}B$!}X2e!'+W$1!#73F;DO4S;E!{`&F!v~-!#;l-:y!#;W%S;GQ!$%^5:yO3S;H!&\~$;I!#xo'!#<b'!#rY2!tE%!'Wm%;K!#I/+!|3%g0328!$<16:xO4O2!#7`+Q!t;,!#7Z%vQ;FO1S;L!s1$GO!&fn&;3!#>7@!#4V$MO!&fn6;2!&fn6:z!vL,!#r=2!uV%N!#4w%O!sL$!#Wn4!#3z$!&5I05Q;L!s~,!{x3;DO4!#[/$;KO!$Gu2!&:h5:xO4S;PO1S;QO2Q1?Q;Q!#s11!x%$R!ss+!$H44!sH%!'}L&2!vk$RQ!s7%W!t=7TO!&Vx,Q1!&i~J!vR%UO3S;!#]z$S;WO1Q!#75&Q14Q;F!so&;E!#z'3!se%XO3O2S;!&@$%O!$#:,eQ!&iw2!#?:%k!&~O$Q14Q!&il$!&iY$:|!&iL%!v7&!#[Y&f!$qi'3Q14Q:|!s>,!&6d&S;Z!s]'!#@7$!&h}$!&hH-!&gr-h!t02Q!&=n';!'Sy,Q!&P[-Q!&=^$;[!to,!&f|$!&f/%?!v:7\!sG$!&eQ1=!uE-3`!sq%;[!&F/'!s:$!s$?!&Hlz4O!%Os/!%OqQ!zh&N!$Of$;]!&Ho1!&tI';^O!&tI/Q;B!#cR$;_!vE0!$#w2!vo%`!&Gm1;`!&Gm';KQ;LO!yT4Q;J!yU1;K!s?-!yV'!s\';W!sb0!$$e2!tS%!%%i$!sl'a!sl/Q1!&G@@!sg%bO!&G@3Q;QQ1jQ;P!&Fy,;T!$KV0;YQ!#4'%LQ1=Q;!%>z%;X!&FgC!tE%c!v83N!{],O!s=0!&F?,;N!{_&d!vz,;FQ;I!tf-L!&EuC;M!&Eu;!|3%!&EO&!$O/9;D!&EE4!$-G3!u\%e!x]/!u9%eQ!#\j+;dQ!yT+!xM3!#8l$8!sd1!zG3!sK$!&E@4!$/S3!#9/$!&E;JQ!&E62!#6%$5kQ;_Q;CQ:oO!#jC,!uG%S;f!s6,!u++!$Op2;DO4f7Q:|!#e-/!$P>{!#Mt~!#Mtc!&DW6!'5aN!#Gc$PS;g!wR,R!&8w$;h!s6,gO3S;!$p3$!$q/31!$Ub&4NO2S;jQ1LQ4N!%,S$;kO2S;lQ!$px+!%Pe-!$q>,!$qP4!s}'fgO2S;mQ1Lf!$iU$S;nO2S;o!sK0!$jS$f!$jR&S;pQ!$r07!sW+S!sW%S!sW+q!sQ$!&@,6;]O1S;r!&?w+;sO2S;tQ!#Or-!&>B/tQ4M!&?b$;!&?bB;!&?b+;!%/w0;]!#<#%S;x!t36;!&?OB;yO3S;!#X\%S;!#R{$!&8,&iO!$Zy/fiO2!&;4/;|O2!s$OfFQ4t!%1'D!xy%!%494!xyA!%3f@!%1'4!wa%!vm%;{!%3GS!{y$MS;}Q!$~^7!{5&!$y}-!u:G!s\$!zt%!u:5!s8&!u:=!x&/jO3S;~Q!x,/j!x,&S<0!&=1$<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<7O2S<8O2S<9O2S<:O2S<;O2S<<O2S<=O2S<>O2S<?O2S<@O2S<AO2S<BO2S<CO2S<DO2S<EO2S<FO2S<G!%#r-<G!%#r+<F!%#r%;lQ<E!s/$jQ;k!%10x!'9a+!$L9:;j!%10B<HQ2GQ74Q<D!s/$2Q7!%3-67oQ!&12&o!&12$off!%tTNQ7sQ!&-y,o!shCO4S<I!zO&<C!%'C+<B!%dJ&cQ<A!%&w+<@!%&S+<?!%'C+<>!sJ-=!s2'lQ<<!s/$jQ6!wc77{Q!%}^&l!%}^$l!&3qPQ7}Q!%{$2l!smCO4S<J!yJ$oQ<;!s/$mQ;n!t+681Q!%y'&k!%y'$kfg!tnP83Q!%vM,k!shCO4S<K!ve':!w1-9!%-^+<8!%6Z+<7!%6Z+<6!%6Z+<5!|:&;tQ<4!sG&;sQ86Q;rQ7[!%sn'<L!sL$wQ<3!%sn+;!%sn+<M!sF${Q<2Q;x!sF'yO2S<N!%sn+;~Q<1faQ2GQ<0Q6cQ8;Q8<f0Q6}faO!%qc1<O!#_J+S<P!#_Y-!s$;Q15!#60~!#60,8?Q<7!#7rDO2efT!%Gh2u!%7k+!#83~!#8328C!u%$S<QO2S<RO2S<SO2S<TO2S<UO2S<VO2S<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2S<`!#6w/`!#6w,_!#6w,^Q!#5,+]Q!#3N+\!#3N,[!#3N,Z!#3&,Y!{C-X!#3N,W!sJ-V!#3N,UQ!}j,TQ!|3,S!sn-R!|3-Q!%7k+<7Q8TQ!z$~!z$YU!z$[!%7k~!%7kE!#xP~!#xPO4N!#xP'!$~X+=!s%5!#xQO<aO4S<bO1S<!%4O%<c!%,<663Q!sL%dO2Q1?Q<d!%#'9!sw%eO2S<f!sl1!%77$!sl%g!sl&g!%77F!sy%h!tm&h!%1^6!#X#2!sY%!%5c%<i!uH7<!%k0%<!%k05!%774!sw%j!u,&j!%77F!sY%!%6%%<!%jF6!#VB3!sY%!%6%%<l!%3e7c!sY7!%6%%<m!%77F!sY%!%6%%<!%6%8f!sY7!%6%%<!%6%8h!sY7!%6%%<p!sY8j!sY7!%6%%<q!sY8l!sY7!%57%<!%577!$T|2!sY%s!sY&s!%77C<aO!%77,<sQ!%77^!tK%!%6J%<t!t~7!#ka?!sf%uO3S<!%6+%<v!%77C!sV%wO!z{%wQ!}P1!sY+u!sY4x!t1&x!%773<h!#fO$<yO!%77~!%771!#\3~!#\3O4N!#\3'!#72@!#\4MS<z!%6[=<zO4S<{O!%6[:<!#cS%1S<!#on%!%6[?!t:$2!%6[A<z!%6[&<}!#Yw<!tc$!#v70<|Q14Q<!&r8&<!%'I&O!%6[F!ti5<}!#ZC<!tL4!%6[H<aO4O3S<~!#Z`0Q<~O!%6[B!}9$=!&p7$Q=!&p8&!s$U!%6[}!$9l~!$9lb!{r&!+%']4efg!#KS1;Z!'/E1!#e`$;hQ!#eF:!#d};!&6d?!#F\$!#dE:!#d+4!#\n-!#bq-!&{B%=1Q!#b9'=2Q!#ae~!#ae6!ua@!#ae^=2!#aeZ=3Q!#PXP!u:A!#ae]=2Q<!wj$4O2S=5O2S=6O2S=7O2S=8O2S=9O2S=:O2S=;O2S=<O2S==O2S=>O2S=?O2S=@O2S=AO2S=BO2S=CO2S=DO2S=EO2S=FO2S=GO2S=H!#Q7-=H!#Q7+=G!#Q7+=F!#Q7+=E!#Q7+=D!#Q7+=C!&C'+=B!&C'+=!#]k'fQ=@!#Q7+=!%iH'cQ=!#]k'lQ==!#Q7+=<!#Q7+=;!sn-:!#Q7+=9!#ZD+=8!#ZD+=7!#ZD+=6!#ZD+=5Q!#Z&'=4Q!#Yn$!w9$Q=1Q!#Yc'!#Y3/=IO4!s$EQ15!yV~!yV/8?Q=8!{@E!#Y3B!{Y~!{Y48C!u%$S=JO2S=KO2S=LO2S=MO2S=NO2S=OO2S=PO2S=QO2S=RO2S=SO2S=TO2S=UO2S=VO2S=WO2S=XO2S=Y!zz0Y!zz-X!zz-W!zz-V!zz-U!zz-T!zz-S!zz-R!z2-Q!zz-P!zz-O!zz-N!zz-M!zz-!&Ko,=K!zz-J!#Y3+=8Q8TQ!z$~!z$YU!z$[!#Y3~!#Y3~!#Y3~!#Y3'!&,7+!s%1!#Y8O=ZO4S=[O1S=\!#DB%\!#Y89!sL%!&GP%=]!#I`9!sw%^O2S=_!sl1!#Y8$!sl%!&F7%=`!#Y8F!sy%!%k8%=a!#Y8F!sY%!&F7%=!&F76Q=!&I7%=^!#Y8F!sw%c!u,&c!#Y8F!sY%!&G'%=d!#Y8F!sY%!#Zy%=e!#Y8F!sY%!%l^%=f!#Y8F!sY%!%l^%=g!#Y8F!sY%!#][%=h!#Y8F!sY%!#][%=i!#Y8F!sY%!%l@%=j!#Y8F!sY%!#]=%=k!#Y8F!sY%!#]=%=l!#Y8C=Z!#Y8-=l!#Y8_!tK%!#^/%=m!#Y8S!sf%nO3S=!#]f%=o!#Y8C!sV%pO!z{%pQ!}P1!sY+u!sY4!#]c%=q!#Y83=a!#Y8$=r!#Y8~!#Y8~!#Y8t!#77;!#Y=N=s!#Y===sO4S=tO!#Y=:=^!#Y=&=u!#Y=E!t:$2!#Y=A=s!#Y=&=v!#Y=<!tc$!#Y=0=uQ14Q=r!tj'd!#Y=N!ti5=v!#Y=<!tL4!#Y=H=ZO4O3S=w!#Y=1=wO!#Y=B!}>%!#b@%=x!#Y=~!#Y=~!#Y=~!#Y=@!|;,!#YBo!%hCE:jQ;fO2O2S=yQ!%gM,Q!%g&4:j!%g&+=zQ:kQ!%fR'={O2S=|O2S=}O2S=~O2Q=!+;3$wQ;8!%fJ-!$cV'!%q\&Q!%f8J!sF$!%f2&=~Q!%dD'=}!%dD+=|!%dD%=zQ={Q:j!%dD+:kQ!%c3T:qO4S>!+qw%>1!$^R$;C!sT&!#@t2:qO!%c3@;H!%c3Q;U!%c3E!$jE&!%c3P:w!%c3%!%b}B>!$Q:&>0!#D93:q!%b}+;C!#<'&\Q;b!%b},;!$Oa$!uz,!%b}FQ!%bx?:q!%bx2gO!%^I+:j!u1$!%#T&m!+FS%!+=?$>!#4x&!%^K$mfhO2!%bx+;DO1S>3O2fcO2S>4Q1Lfc!%b{$>5O2S>6!uM'S>7Q:k!t7-U!+jF,!yk$mQ7^!|j$>!ua&S>9O2fAQ2GQ>7Q>9!$v:%>2Q>6!%bx$>4Q>5fZQ;D!$3x&E!++o';V!++z+!#Bu1!$R[%4Q1?Q>3!%/B$!s%'!+>L%OQ5P!s5$U!s/'Q!s+$RQ5S!$o`$!s6%S!++L$Q5!t<$!$?&$O!+>}'g00mAQ12Q!,dE$2O2f1!s2&3!$oS$!'&0^!,cG$!+&_%2S>:Q2X!s<'@!s<+;!$\m2!t::5^!'G{Gg033E!tM$ZQ>:O3Q2XQ!t2+O8!''HBi2^4__x!#c|$^i2_4__x!~@%!%$4'2!,iw$2O2Q5_!z9%f!vO$f!$i91!''u$!s+$^!s+$_f0fe!z\-2O1Q:Gf1f3O5!$<9,@fYO!$qo+!$dl$>8Q!$_0+O!%gsB!~#$!|P,!$r7%!|P+Q;!%6E/!|N/Q;cO2Q!|A'Q>5O!$h6+!$`@%!|-+!sR%!%gs3!s>0!%gs4;D!%gs8Q!%gn8!%,5$!%gn':sQ:v!s/$!%gi1:rO4S><Q!%gi$!%ga';DO2Q:RO3S>=Q!%fb4>=Q!%f]JQ!%fX2;1O!%fX4!s;$!$mj3!sP$v!s;6!#C>2!sP%!t77!$kS31!%fX5!s;$!$_231!%fX5!sP%>!sP7z!sP7@!tL7c!sP70!sP7f!s;7h!s;7j!s;7l!s;7n!vY7Z!ta76!sP7!sz7!%fXL;1O4S>>O!%fX4!s;$!#PC/!s8$!#>G/>>!%fX$!%fSA:xO2Q!%fI%>?!|p$1Q:xf1O3S>!$jn$1Q;2f2O3S>A!%fIrT!#H4~!#H4I!&1U$<!&1U3!+tWbS>BQ:_Q!+B9'!}h3>BO4S>C!%d{->C!$xe$:o!%d{G><e!#3g%>?Q>@Q!wf+>BQ:aQ!%ccD>BO4O1S>D!#Qw+!{D3>BO!%cc<>B!%cc@>!&';%>E!%cc?!t2'3Q!sO$!%ccM:u!%cc+:t!%cc+g!%cc-`3Hfl!s_$`i2a3Hw!%Zs$a!%ZG>!%c^,Nf0f3O7!s:$\fEf!%_I~!%_IW!|>I1QQ11g00lC!%ol~!%ol;!,N'$<f`Q!,Mo`S>F!|m%!~_7>F!,If=!sc$GO2S>H!%bD:>H!#A'+!#OA4>GO!%bDB!sI-!sF%v!sF5!%bD/!y`~!y`V!%^['cfb!ws$!%f'9>IO2S>J!ve<J!ve@I!veEI!veBI!ve2!}a$!%e|s!#X]8i2b3Hfr!~n$b!tA/i2c2H!tY%c!t,DS!#5:,!sRB!s+$8!sL+1!sL,!#T4$!sL-M!sLHJ!sLCi2d2H!#XI$di2e3Ho!u_%!uS%!vt&i2f3Hp!#6W$fi2g3Hp!sL%gi2h3Hf!&D<$hi2i3Hst!s3$ii2j3Hlv!s3$ji2k3H!,k-%ki2l1!t@%li2m2!sW&mi2n2!sV&!-6_$Pi2o4pat!,LD$oi2p2!t8&!%@w$Hi2q1q!s1$qi2r1!s<%!#8@$5i2s1s!s1$so").
Qed.

(** gzopen_s's post for the fresh handle, from the ghost facts after the open (and lseek). *)
Lemma mo_final : forall Y C path s0 s mo (g4 : G) p q md dr lv st E v,
  v = bv_unsigned (alloc_fd (gs_fds s0)) ->
  (md = GZ_READ /\ (dr = 1 \/ dr = -1) \/ md = GZ_WRITE /\ (dr = 0 \/ dr = 1)) -> -1 <= lv <= 9 -> 0 <= st <= 4 ->
  3 <= v <= 4096 -> Forall (fun c => 0 < c < 256) path -> zlen path < 32 ->
  (forall g : G, g_size g = 0 -> s_ain (g_strm g) = 0 -> g_seek g = 0 -> obound g <= C) -> C < WFILE_MAX ->
  own_g (hblk (Some (set_ain 0 (set_pos 0 g4))) ++ Y) s mo ->
  gs_fds s = fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) E -> gfd s v = Some E ->
  fs_lookup (gs_fs s) (bytes_of path) = Some [] -> only_fd (gs_fds s) v (bytes_of path) = true ->
  (md = GZ_READ /\ E = FdFile (bytes_of path) (wz 0)
   \/ md = GZ_WRITE /\ (E = FdFileW (bytes_of path) (wz 0) \/ E = FdFileA (bytes_of path) (wz 0))) ->
  (gs_fs s = gs_fs s0 \/ (fs_under (gs_fs s0) (bytes_of path) = false /\ gs_fs s = fs_set (gs_fs s0) (bytes_of path) [])) ->
  fs_under (gs_fs s0) (bytes_of path) = false ->
  err_result (mo_rs md (mo_g0 p q md v path dr lv st)) Z_OK g4 ->
  g_msg g4 = None ->
  h_own Y C (Some (set_ain 0 (set_pos 0 g4))) s mo /\ open_ok (Some (set_ain 0 (set_pos 0 g4)))
  /\ (gs_fs s = gs_fs s0 \/ (fs_under (gs_fs s0) (bytes_of path) = false /\ gs_fs s = fs_set (gs_fs s0) (bytes_of path) []))
  /\ (forall g, Some (set_ain 0 (set_pos 0 g4)) = Some g ->
        g_fd g = bv_unsigned (alloc_fd (gs_fds s0)) /\ fd_on s (g_fd g) (bytes_of path)
        /\ (exists e, gs_fds s = fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) e)
        /\ fs_under (gs_fs s0) (bytes_of path) = false /\ g_size g = 0 /\ g_seek g = 0 /\ flen s (g_fd g) = 0)
  /\ (Some (set_ain 0 (set_pos 0 g4)) = None -> gs_fds s = gs_fds s0).
Proof.
  intros Y C path s0 s mo g4 p q md dr lv st E v Ev Hmd Hlv Hst Hv Hpb Hpl Hob HC Ho Efd HgE Hfs Hof HE Hfsp Hu Her Hmsg.
  assert (Hflen : flen s v = 0).
  { unfold flen. rewrite HgE. destruct HE as [[_ ->]|[_ [-> | ->]]]; cbv beta iota; [reflexivity| |];
      rewrite Hfs; reflexivity. }
  assert (HW : md = GZ_WRITE -> wr_roomb s v 0 = true /\ flen s v = 0).
  { intros Hw. split; [|exact Hflen].
    destruct HE as [[Hm _]|[_ [-> | ->]]]; [rewrite Hm in Hw; exfalso; unfold GZ_READ, GZ_WRITE in Hw; lia| |];
      unfold wr_roomb; rewrite HgE; cbv beta iota; rewrite Hfs; cbv beta iota; rewrite Hof; reflexivity. }
  assert (HR : md = GZ_READ -> rd_emptyb s v = true /\ rd_offb s v = true).
  { intros Hr. destruct HE as [[_ ->]|[Hm _]]; [| rewrite Hm in Hr; exfalso; unfold GZ_READ, GZ_WRITE in Hr; lia].
    split; [unfold rd_emptyb; rewrite HgE; cbv beta iota; rewrite Hfs; reflexivity|].
    unfold rd_offb. rewrite HgE. reflexivity. }
  destruct (mo_fresh_ok s g4 p q md v path dr lv st C Hmd Hlv Hst Hv Hpb Hpl HW HR Hob HC Her Hmsg)
    as (Hk & Hop & Hsz & Hsk & Hfd).
  split; [split; [exact Ho| exact Hk]|]. split; [exact Hop|]. split; [exact Hfsp|].
  split; [| intros E'; discriminate E'].
  intros g Eg. injection Eg as <-.
  rewrite Hfd. split; [exact Ev|].
  split; [exists E; split; [exact HgE| destruct HE as [[_ ->]|[_ [-> | ->]]]; reflexivity]|].
  split; [exists E; exact Efd|]. split; [exact Hu|]. split; [exact Hsz|]. split; [exact Hsk| exact Hflen].
Qed.

(** Closed boolean tests: computed. *)
Local Ltac zc :=
  repeat match goal with
  | |- context [?a =? ?b] =>
      let v := eval vm_compute in (a =? b) in
      lazymatch v with
      | true => change (a =? b) with true
      | false => change (a =? b) with false
      end
  | |- context [?a >? ?b] =>
      let v := eval vm_compute in (a >? b) in
      lazymatch v with
      | true => change (a >? b) with true
      | false => change (a >? b) with false
      end
  end.
Local Ltac zr := zc; cbn [andb negb orb]; cbv beta iota zeta.

(** gz_reset's result on a fresh read handle whose start offset was set to 0 is [mo_rs]'s: setting the start of
    [mo_g0] to 0 leaves it unchanged. *)
Lemma mo_rsk_rd : forall p q fd path dr lv st g4,
  err_result (set_skip14 0 (set_again 0
    (if g_mode (set_start 0 (mo_g0 p q GZ_READ fd path dr lv st)) =? GZ_READ
     then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 (set_start 0 (mo_g0 p q GZ_READ fd path dr lv st))))))
     else set_reset 0 (set_past 0 (set_have 0 (set_start 0 (mo_g0 p q GZ_READ fd path dr lv st))))))) Z_OK g4 ->
  err_result (mo_rs GZ_READ (mo_g0 p q GZ_READ fd path dr lv st)) Z_OK g4.
Proof. intros p q fd path dr lv st g4 H. exact H. Qed.

(** ... and on a fresh append handle set to write mode, [mo_rs]'s for the write handle: [mo_g0] in append mode with
    its mode set to write is [mo_g0] in write mode. *)
Lemma mo_rsk_ap : forall p q fd path dr lv st g4,
  err_result (set_skip14 0 (set_again 0
    (if g_mode (set_mode GZ_WRITE (mo_g0 p q GZ_APPEND fd path dr lv st)) =? GZ_READ
     then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0
            (set_mode GZ_WRITE (mo_g0 p q GZ_APPEND fd path dr lv st))))))
     else set_reset 0 (set_past 0 (set_have 0 (set_mode GZ_WRITE (mo_g0 p q GZ_APPEND fd path dr lv st))))))) Z_OK g4 ->
  err_result (mo_rs GZ_WRITE (mo_g0 p q GZ_WRITE fd path dr lv st)) Z_OK g4.
Proof. intros p q fd path dr lv st g4 H. exact H. Qed.

Lemma gzopen_m :
  gzopen_s dblocks iblocks dsinv obound strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
    i_reset i_end.
Proof.
  intros Y C path mode s0 Hn Hpb Hpl Ha Hnm Hemp Hcan Hob HC.
  match goal with |- mspec _ _ ?Q => set (POST := Q) end.
  unfold gzopen, gz_open.
  apply mspec_pointwise. intros s1 mo1 [-> Ho1].
  pose proof (own_k_intro _ _ _ Ho1) as Hk1.
  eapply mo_gbind.
  { eapply mspec_pre; [apply (g_malloc_spec_k Y GZ_STATE_SIZE (gs_fds s0) (gs_fs s0)); unfold GZ_STATE_SIZE; lia|].
    intros s mo [-> ->]. exact Hk1. }
  intros [p|]; cbv beta iota.
  2:{ apply mo_gret. intros s mo (Ho & Ef & Efs). unfold POST.
      split; [apply h_own_None; exact Ho|]. split; [split; intros g E; discriminate E|].
      split; [left; exact Efs|]. split; [intros g E; discriminate E| intros _; exact Ef]. }
  (* the NULL returns: the state freed (then the path) *)
  assert (HN1 : mspec (own_k (fst p :: Y) (gs_fds s0) (gs_fs s0))
                      (gbind gops (gfree gops (Some p)) (fun _ => gret gops None)) POST).
  { eapply mo_gbind; [apply (g_free_spec_k Y p (gs_fds s0) (gs_fs s0))|].
    intros u. apply mo_gret. intros s mo (Ho & Ef & Efs). unfold POST.
    split; [apply h_own_None; exact Ho|]. split; [split; intros g E; discriminate E|].
    split; [left; exact Efs|]. split; [intros g E; discriminate E| intros _; exact Ef]. }
  destruct (parse_mode mode mode0) as [pm|] eqn:Epm.
  2:{ eapply mspec_pre; [exact HN1| intros s mo H; exact H]. }
  pose proof (mo_parse mode mode0 pm mo_mode0 Epm) as Hpm.
  destruct pm as [md lv st dr ce ex nb]. destruct Hpm as (Hm & Hl & Hs & Hd).
  cbn [pm_mode pm_level pm_strategy pm_direct pm_cloexec pm_excl pm_nonblock] in *.
  destruct Hm as [-> | [-> | [-> | ->]]]; destruct Hd as [-> | [-> | ->]]; zr.
  (* NULL: no mode; 1.4 (O4): reading with 'T', writing or appending with 'G' *)
  1-3, 6, 7, 10: eapply mspec_pre; [exact HN1| intros s mo H; exact H].
  (* READ ('G': direct -1; else 1), WRITE and APPEND (direct 0 or 1): the path, the open *)
  all: eapply mo_gbind;
         [eapply mspec_pre; [apply (g_malloc_spec_k (fst p :: Y) (zlen path + 1) (gs_fds s0) (gs_fs s0)); unfold zlen; lia|
                             intros s mo H; exact H]|].
  all: intros [q|]; cbv beta iota; [| eapply mspec_pre; [exact HN1| intros s mo H; exact H]].
  all: assert (HN2 : mspec (own_k (fst q :: fst p :: Y) (gs_fds s0) (gs_fs s0))
                           (gbind gops (gfree gops (Some q)) (fun _ => gbind gops (gfree gops (Some p)) (fun _ => gret gops None)))
                           POST)
         by (eapply mo_gbind; [apply (g_free_spec_k (fst p :: Y) q (gs_fds s0) (gs_fs s0))| intros u; exact HN1]).
  all: apply mspec_pointwise; intros s2 mo2 Hk2; pose proof Hk2 as (Ho2 & Ef2 & Efs2).
  all: eapply mo_gbind;
         [eapply mspec_pre;
            [apply (mo_c_open (fst q :: fst p :: Y) path _ ce ex nb s2);
               [ first [left; reflexivity| right; left; reflexivity| right; right; reflexivity]
               | exact Hn
               | apply mo_guard; [rewrite Ef2; exact Hnm| rewrite Efs2; exact Hemp]
               | rewrite Ef2; exact Ha ]
            | intros s mo [-> ->]; split; [reflexivity| exact Ho2]]|].
  all: intros rfd; apply mspec_pointwise; intros s3 mo3 (Ho3 & [(-> & Hok & Hlk & Es3) | ((e & ->) & ->)]);
         cbv beta iota zeta.
  2, 4, 6, 8, 10, 12: eapply mspec_pre; [exact HN2| intros s mo [-> ->]; split; [exact Ho3| split; assumption]].
  all: assert (Hr : fd_rangeb (bv_unsigned (alloc_fd (gs_fds s0))) = true)
         by (unfold fd_rangeb; apply andb_true_iff; split; [apply Z.leb_le| apply Z.ltb_lt]; lia).
  - (* READ *)
    apply mo_gbind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (mo_rd_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_READ ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3. rewrite Hokb in Hok.
    destruct (fs_lookup (gs_fs s2) (bytes_of path)) as [d|] eqn:El; [|discriminate Hok].
    rewrite Efs2 in El. pose proof (Hemp d El) as Ed. subst d.
    assert (Hu : fs_under (gs_fs s0) (bytes_of path) = false)
      by (destruct (fs_under (gs_fs s0) (bytes_of path)) eqn:U; [rewrite (Hcan eq_refl) in El; discriminate El| reflexivity]).
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some []) by (rewrite Efs3, Efs2; exact El).
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_start_rd (fst q :: fst p :: Y) s3 _ (FdFile (bytes_of path) (wz 0)) (bytes_of path));
        [exact Hr| exact HgE| reflexivity| exact Hfs3| unfold is_wfd; rewrite HgE; reflexivity|].
      cbv beta.
      apply (mo_reset_ret Y p q _ (ml_moved s3 (bv_unsigned (alloc_fd (gs_fds s0))) (FdFile (bytes_of path) (wz 0)))).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_READ _ lv st (FdFile (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs Ha
                  Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu (mo_rsk_rd p q _ path _ lv st g4 Her) Hmsg).
        + left. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. unfold ml_moved. cbn [gs_fds set_ghost]. rewrite Efd3, Z_to_bv_bv_unsigned, md_insert_insert.
          reflexivity.
        + unfold gfd. rewrite Ef5. exact (ml_gfd_moved s3 _ _).
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5, ml_only_moved. exact Hof.
        + left. split; reflexivity.
        + left. rewrite Efs5. unfold ml_moved. cbn [gs_fs set_ghost]. rewrite Efs3, Efs2. reflexivity. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* READ *)
    apply mo_gbind_ret. cbv beta. cbn [g_mode]. zr.
    destruct (mo_rd_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_READ ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3. rewrite Hokb in Hok.
    destruct (fs_lookup (gs_fs s2) (bytes_of path)) as [d|] eqn:El; [|discriminate Hok].
    rewrite Efs2 in El. pose proof (Hemp d El) as Ed. subst d.
    assert (Hu : fs_under (gs_fs s0) (bytes_of path) = false)
      by (destruct (fs_under (gs_fs s0) (bytes_of path)) eqn:U; [rewrite (Hcan eq_refl) in El; discriminate El| reflexivity]).
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some []) by (rewrite Efs3, Efs2; exact El).
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_start_rd (fst q :: fst p :: Y) s3 _ (FdFile (bytes_of path) (wz 0)) (bytes_of path));
        [exact Hr| exact HgE| reflexivity| exact Hfs3| unfold is_wfd; rewrite HgE; reflexivity|].
      cbv beta.
      apply (mo_reset_ret Y p q _ (ml_moved s3 (bv_unsigned (alloc_fd (gs_fds s0))) (FdFile (bytes_of path) (wz 0)))).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_READ _ lv st (FdFile (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs Ha
                  Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu (mo_rsk_rd p q _ path _ lv st g4 Her) Hmsg).
        + left. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. unfold ml_moved. cbn [gs_fds set_ghost]. rewrite Efd3, Z_to_bv_bv_unsigned, md_insert_insert.
          reflexivity.
        + unfold gfd. rewrite Ef5. exact (ml_gfd_moved s3 _ _).
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5, ml_only_moved. exact Hof.
        + left. split; reflexivity.
        + left. rewrite Efs5. unfold ml_moved. cbn [gs_fs set_ghost]. rewrite Efs3, Efs2. reflexivity. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* WRITE *)
    apply mo_gbind_ret. cbv beta. cbn [g_mode]. zr. apply mo_gbind_ret. cbv beta.
    destruct (mo_wr_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_WRITE ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3.
    pose proof (Hokb Hok) as Hu. rewrite Efs2 in Hu.
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some [])
      by (rewrite Efs3, GzGhost.fs_lookup_set, path_eqb_refl; reflexivity).
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_reset_ret Y p q _ s3).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_WRITE _ lv st (FdFileW (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs
                  Ha Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu Her Hmsg).
        + right. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. exact Efd3.
        + unfold gfd. rewrite Ef5. exact HgE.
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5. exact Hof.
        + right. split; [reflexivity| left; reflexivity].
        + right. split; [exact Hu|]. rewrite Efs5, Efs3, Efs2. reflexivity. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* WRITE *)
    apply mo_gbind_ret. cbv beta. cbn [g_mode]. zr. apply mo_gbind_ret. cbv beta.
    destruct (mo_wr_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_WRITE ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3.
    pose proof (Hokb Hok) as Hu. rewrite Efs2 in Hu.
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some [])
      by (rewrite Efs3, GzGhost.fs_lookup_set, path_eqb_refl; reflexivity).
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_reset_ret Y p q _ s3).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_WRITE _ lv st (FdFileW (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs
                  Ha Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu Her Hmsg).
        + right. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. exact Efd3.
        + unfold gfd. rewrite Ef5. exact HgE.
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5. exact Hof.
        + right. split; [reflexivity| left; reflexivity].
        + right. split; [exact Hu|]. rewrite Efs5, Efs3, Efs2. reflexivity. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* APPEND *)
    destruct (mo_ap_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_APPEND ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3.
    pose proof (Hokb Hok) as Hu. rewrite Efs2 in Hu.
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some []).
    { rewrite Efs3, GzGhost.fs_lookup_append_open, path_eqb_refl, Efs2.
      destruct (fs_lookup (gs_fs s0) (bytes_of path)) as [d|] eqn:El; [rewrite (Hemp d ltac:(first [exact El | reflexivity]))|]; reflexivity. }
    assert (Hwr : wr_roomb s3 (bv_unsigned (alloc_fd (gs_fds s0))) 0 = true).
    { unfold wr_roomb. rewrite HgE. cbv beta iota. rewrite Hfs3. cbv beta iota. rewrite Hof. reflexivity. }
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_end_ap (fst q :: fst p :: Y) s3 _ (FdFileA (bytes_of path) (wz 0)) (bytes_of path));
        [exact Hr| exact HgE| reflexivity| exact Hfs3| exact Hwr|].
      cbv beta. cbn [g_mode set_mode]. zr. apply mo_gbind_ret. cbv beta.
      apply (mo_reset_ret Y p q _ (ml_moved s3 (bv_unsigned (alloc_fd (gs_fds s0))) (FdFileA (bytes_of path) (wz 0)))).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_WRITE _ lv st (FdFileA (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs
                  Ha Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu (mo_rsk_ap p q _ path _ lv st g4 Her) Hmsg).
        + right. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. unfold ml_moved. cbn [gs_fds set_ghost]. rewrite Efd3, Z_to_bv_bv_unsigned, md_insert_insert.
          reflexivity.
        + unfold gfd. rewrite Ef5. exact (ml_gfd_moved s3 _ _).
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5, ml_only_moved. exact Hof.
        + right. split; [reflexivity| right; reflexivity].
        + rewrite Efs5. unfold ml_moved. cbn [gs_fs set_ghost]. rewrite Efs3, Efs2. unfold append_open_fs.
          destruct (fs_lookup (gs_fs s0) (bytes_of path)) eqn:El; [left; reflexivity| right; split; [exact Hu| reflexivity]]. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
  - (* APPEND *)
    destruct (mo_ap_fl ce ex nb (bytes_of path) (gs_fs s2) s2) as (Hent & Hofs & Hokb).
    destruct (mo_opened s0 s2 s3 (bytes_of path) (gz_oflag GZ_APPEND ce ex nb) Ef2 Hnm Hlk Es3) as (HgE & Hof & Efd3 & Efs3).
    rewrite Hent in HgE, Efd3. rewrite Hofs in Efs3.
    pose proof (Hokb Hok) as Hu. rewrite Efs2 in Hu.
    assert (Hfs3 : fs_lookup (gs_fs s3) (bytes_of path) = Some []).
    { rewrite Efs3, GzGhost.fs_lookup_append_open, path_eqb_refl, Efs2.
      destruct (fs_lookup (gs_fs s0) (bytes_of path)) as [d|] eqn:El; [rewrite (Hemp d ltac:(first [exact El | reflexivity]))|]; reflexivity. }
    assert (Hwr : wr_roomb s3 (bv_unsigned (alloc_fd (gs_fds s0))) 0 = true).
    { unfold wr_roomb. rewrite HgE. cbv beta iota. rewrite Hfs3. cbv beta iota. rewrite Hof. reflexivity. }
    rewrite Ef2.
    eapply mspec_pre.
    { apply (mo_end_ap (fst q :: fst p :: Y) s3 _ (FdFileA (bytes_of path) (wz 0)) (bytes_of path));
        [exact Hr| exact HgE| reflexivity| exact Hfs3| exact Hwr|].
      cbv beta. cbn [g_mode set_mode]. zr. apply mo_gbind_ret. cbv beta.
      apply (mo_reset_ret Y p q _ (ml_moved s3 (bv_unsigned (alloc_fd (gs_fds s0))) (FdFileA (bytes_of path) (wz 0)))).
      - rewrite hblk_eq. reflexivity.
      - intros _. reflexivity.
      - intros g4 s5 mo5 (Ho5 & Ef5 & Efs5) Her Hmo4 Hmsg. unfold POST.
        refine (mo_final Y C path s0 s5 mo5 g4 p q GZ_WRITE _ lv st (FdFileA (bytes_of path) (wz 0)) _ eq_refl _ Hl Hs
                  Ha Hpb Hpl Hob HC Ho5 _ _ _ _ _ _ Hu (mo_rsk_ap p q _ path _ lv st g4 Her) Hmsg).
        + right. split; [reflexivity| first [left; reflexivity| right; reflexivity]].
        + rewrite Ef5. unfold ml_moved. cbn [gs_fds set_ghost]. rewrite Efd3, Z_to_bv_bv_unsigned, md_insert_insert.
          reflexivity.
        + unfold gfd. rewrite Ef5. exact (ml_gfd_moved s3 _ _).
        + rewrite Efs5. exact Hfs3.
        + rewrite Ef5, ml_only_moved. exact Hof.
        + right. split; [reflexivity| right; reflexivity].
        + rewrite Efs5. unfold ml_moved. cbn [gs_fs set_ghost]. rewrite Efs3, Efs2. unfold append_open_fs.
          destruct (fs_lookup (gs_fs s0) (bytes_of path)) eqn:El; [left; reflexivity| right; split; [exact Hu| reflexivity]]. }
    intros s mo [-> ->]. split; [reflexivity| exact Ho3].
Qed.

End Open.
