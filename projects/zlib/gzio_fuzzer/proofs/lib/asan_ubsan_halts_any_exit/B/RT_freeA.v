(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_freeA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 300 lines of code is new or changed and 1 line of the source is left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_freeA () := KReplay.lz_vm "##~XC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B7RT_fkit7fk_slot!szkgeo0:geo_of_ARTK!s}f8RT_state4ckst02I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!uXg;R_prim_defs2rbC!uTpl_SB!sxp3lay!swp6p_abeg!w+<3add!t?fA;R_sizeclass9ClassSize!tE=mul!sC<6of_natC!yK19Datatypes6lengthI!zgu0!y5qr_st!sxp2pr!svp7r_muse!s{q8kUserCapK!x/+7Numbers7BinNums1Z02!sD=8positive!sKI3!#3I=t!tR@1!unp5l_PR!~mliface8SEGTOP_A!s|g6Layout@K_HIGH_SHADOW_hi!w&G!vHq7l_ACEIL!~}=pow!#4Dr7rz!s3$!#9Kiglue_defs3ru8!#:~72eq00I!z>?!#3ufA6Shadow4shad!vo=sub!sC=div!tXn3SH!#;[r_T!}`sDNB!sysS!#>Jh!#Cm&6fk_p!#@?h6RT_sep9geo_gran!#5l,!zn/or01I!#<c:4prod00K!sFA1C4!y{&5Lists4List2In!s]=list02!#7/sA!xMtTCX!zCtTV!sysFSB!w2B1K!#4[:!#83p>startup!z0%s!t&p8!sz$_ok!#Dr<moduloI!{O;!#Cpg!#<@%?K_LOW!#<?&lo!}in<live_in!#OWk!va+6p_ubeg!tzn8rz_fac!xYi;RT_freelift<fl!uv$_room!#5fnabeg_mod8!#7^n8fk_aceil!#6c;2!zt<7div_mo!#=^34Znat5Nat2Z9is_nonneg!#6i'9micromega9SatDivModCZ_mod!sP&!sW'!tE;>pow_po!t#'!|C84True!#T]=:pow!sf+!tg4:ZM!s1';!s_%!w+$!#AV-!#4[70K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#8~3!uO31!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool!#?m>!sF$1!t@A=!t@0C!y[<4f!xF5!{t%5Fals!{u?=mod!|a$bound!}aCdiv!}a1!waI5!#3i73a!ye:!};;2!t<D5Psatz06!sOK2!wf<3nat!sEC!u2O1!#3#?3!sD@2!}%F8!sJF5!sJF3!}FE!v4=6option!u#8!sk2!t6F5!ysI!#YM<Bdiv_le_lower!{G%!wxN3!y[K5!sOK7C!{m78eq_ind_r!#<\<mod_!#bg>8mul_com!#?[n7mod8_of!#HT9x!#HTlfreeA:shad_add8'!u~=add_mod!#A<n<fk_!tI$mono!#<S';setoid_ring<Ring_polynom!zY&!#<R+!sP/:!t~%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK5!sPL4!sPL6!sPL3K!#B_<!ui9!sl0>mk_monpol_list!#[=<opp!sC=eq!#[w<7quotrem!xFE3Mon00!sNFPol!xl:!sN2eq!sLE:norm!xg%!~y86!~y%!#6%D7!#ge=N!#W\l!}`$8!|=$rng!#J<@pos!uJ83no!xY=6divid!#qE<:mod_!sJ%!#cQ9x!#F?7!#7574!vv>!xV$1!vt>Z03!#D&;:comparison!#D0=!sL/!whf3Lib9LiaTuning9zify_done!#>2E6!ywE4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Definition W_A1 (T DNB SSB M n usp : Z) : list ivl :=
  [(T + 2824, T + 2840); (0x1a3c48, 0x5b3c70); (DNB, DNB + 2 ^ 20); (SSB, SSB + 2 ^ 23); (M, M + 24);
   (shad (M + 16), shad (M + 16) + ru8 n / 8); (usp - 2400, usp - 2128)].
Definition IZ_A : list ivl := [(0x1a3c48, 0x5b3c70)].

Lemma shad_add8' : forall a x, a mod 8 = 0 -> x mod 8 = 0 -> shad (a + x) = shad a + x / 8.
Proof.
  intros a x Ha Hx. unfold shad. apply Z.mod_divide in Ha, Hx; try (clear; lia). destruct Ha as [qa Ea]. destruct Hx as [qx Ex]. subst a x.
  replace (qa * 8 + qx * 8) with ((qa + qx) * 8) by ring. rewrite !Z.div_mul by lia. lia.
Qed.

Lemma shad_lo : forall x, 0 <= x -> SHB <= shad x.
Proof. intros x Hx. unfold shad. pose proof (Z.div_pos x 8 ltac:(lia) ltac:(lia)). lia. Qed.
Lemma shad_hi : forall x, x <= 2 ^ 47 -> shad x <= 2 ^ 44 + SHB.
Proof. intros x Hx. unfold shad. assert (x / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia). lia. Qed.

Lemma shad_rng : forall x, 0 <= x <= 2 ^ 47 -> SHB <= shad x <= 2 ^ 44 + SHB.
Proof. intros x Hx. unfold shad. pose proof (Z.div_pos x 8 ltac:(lia) ltac:(lia)). assert (x / 8 <= 2 ^ 44) by (apply Z.div_le_upper_bound; lia). lia. Qed.

Section SegA.
Variables (Σ : rtsA) (m : mem) (c : Z) (i : nat) (n usp : Z).
Hypothesis HA : ART_A Σ m.
Hypothesis Hc : 1 <= c <= 31.
Hypothesis Hn : nth_error (r_st (pr Σ c)) i = Some (CkAlloc n).
Hypothesis Hn1 : 1 <= n.
Hypothesis Hsp : l_ACEIL (lay Σ) + 0x10000 <= usp.
#[local] Notation L := (lay Σ).
#[local] Notation T := (l_T (lay Σ)).
#[local] Notation SB := (l_SB (lay Σ)).
#[local] Notation PRB := (l_PRB (lay Σ)).
#[local] Notation DNB := (l_DNB (lay Σ)).
#[local] Notation SSB := (l_SSB (lay Σ)).
#[local] Notation AB := (p_abeg (l_SB (lay Σ)) c i).
#[local] Notation S := (ClassSize c).
#[local] Notation M := (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16).
#[local] Notation W := (W_A1 (l_T (lay Σ)) (l_DNB (lay Σ)) (l_SSB (lay Σ)) (p_abeg (l_SB (lay Σ)) c i + rz_size n - 16) n usp).
#[local] Notation D := [(c, i)].
#[local] Notation TZ := [(l_T (lay Σ) + 2824, l_T (lay Σ) + 2840)].

Lemma sa_geo :
  0 < PRB /\ SEGTOP_A <= PRB /\ K_HIGH_SHADOW_hi <= PRB /\ PRB + 0x2000011000 <= l_ACEIL L /\ PRB <= SB /\ SB + 2 ^ 37 + 4096 <= PRB + 0x2000011000
  /\ rb SB c <= AB /\ AB + S <= rb SB c + ClassSize c * Z.of_nat (length (r_st (pr Σ c))) /\ rb SB c + kUserCap <= SB + 2 ^ 37
  /\ ClassSize c * Z.of_nat (length (r_st (pr Σ c))) <= kUserCap
  /\ 16 <= rz_size n /\ rz_size n + ru8 n <= S /\ 8 <= ru8 n /\ n <= ru8 n
  /\ shad (M + 16) = shad AB + rz_size n / 8 /\ shad (M + 16) + ru8 n / 8 <= shad (AB + S) /\ SHB <= shad AB /\ shad (AB + S) <= 2 ^ 44 + SHB
  /\ 0 < T /\ T + 4096 <= l_ACEIL L /\ 0 < DNB /\ SEGTOP_A <= DNB /\ DNB + 2 ^ 20 <= l_ACEIL L /\ 0 < SSB /\ SEGTOP_A <= SSB
  /\ SSB + 2 ^ 23 <= l_ACEIL L /\ 2 ^ 44 + SHB <= l_ACEIL L /\ l_ACEIL L <= 2 ^ 47 /\ 0 <= rb SB c
  /\ SHB <= shad (M + 16) /\ shad (M + 16) + ru8 n / 8 <= 2 ^ 44 + SHB /\ PRB <= M /\ M + 24 <= PRB + 0x2000011000 /\ shad AB <= shad (M + 16)
  /\ shad (M + 16) + ru8 n / 8 = shad (AB + rz_size n + ru8 n) /\ 32 <= S /\ (16 < rz_size n -> 32 <= rz_size n)
  /\ PRB <= AB /\ AB + S <= PRB + 0x2000011000 /\ 0 <= ru8 n / 8 /\ 0 <= rz_size n / 8.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_freeA ()) [] "#,T&p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000p,2Σg001D!s0$p,1mp,2HAO3S10p,1cp,1ig002[p,1nO1p,2Hcp,2HnO7g003oS11g004JS12g004fg0069g007KS13!sz$O1O1S14p,1cO2S15g008\Q!s7%p,1iO3S16O2S17Q11Q!sm$:0S18Q16g00:MS19!sb$1O2S1:Q18Q!sj$;gS1;Q!sB'g00<Dg00<dg00=Dg00>Xg00?j!uM'!tJ$<!sk%=O1S1>O2S1?O2O2S1@!tH$1Q12Q1?g00A:Q1<O1S1AO2!s;$Ag00BOS1B!sV%C!tu%CeS1Dg00DCS1EQ!s%-g00DhS1F!uq%GO1S1HO1S1IO1S1JO1S1KQ!uL/LO2S1MO2S1NO2!tW$7Q1NQ!vy$EMS1Og00EiS1Pg00FGQ!vw0QO2S1R!vY+GZS1SQ!s<%T!s<+I0S1U!s<&V!u`'8Q1QQ1DQ!u21!s%8g00JLS1W!s:-W!s^G!s%-JO1!s$/S1XO1S1Y!s4'Z!s?,[!sP1!s$9S1\O2S1]g00K1!v01^O2S1_!u\'QQ14O2S1`!um-8Q14g00LFS1a!ux'!ws&b!s6$!uS%WQ!x&%cO1S1dO1S1eO1S1fO2S1gO2S1h!sS$!u?$iO2Q1]O2S1j!x/'1Q!yo&!tC%5Q1BO2Q1hO2S1k!z,+!s<$S1l!s7'DQ!y=%mg00LcS1n!}/%O2S1o!st-!s=&g00N;S1p!sK'!ym0q!sz-!z>$rQ!sP,S1s!sE%p,1n!s>0t!z7%OOS1ug00OiS1vg00PGS1wQ18g00QWS1x!tU$6Q!to/yQ1mO2S1z!s-&{O1S1|!sO$wQ16O1S1}g00R4S1~!s_+Q1rO2S20O2S21O3!uZ-|Q1~!th+!sM&2O2S23!sv$:O1S24!|?&2g00RQS25Q1}O2S26!sn&24!sq$aQ!xH&!z{+W!xd-27O1S28O1S29O1S2!t$$;O2S2<Q25O2S2=O2S2>!sz$OQ!}>$S`!z402?O2S2!x^-2?Q1iO2S2AQ!zP$2B!sd/U!zr12CO2S2D!sd'SQ!s7%E!su-C!u;3!u'%FO1S2GO1S2HO2S2IO2!t=&J!t=/VD!t=1KO2S2L!t=-!s7$M!t=-K!t=-WQ!v:%NO1S2OO2S2P!t5+Q!w-'=!s7&!#49%Q1^!sh1!sc$SO1S2TO2S2UO2S2!#49'PQ1!w,$W!st'5Q1|!xH'Q23Q2=!s4+1QQ1zO2S2X!t},1z!#4w0W!xH+YO1S2ZO1S2[O1S2\!}]'2]!sd'}!t9,uQ1vQ!yt&8Q1y!{}/2^O1S2_!z_&L!v|'m!{g/2`!sx$K!s:0apB1000S2b!u7-6O2S2c!s7':!tb&d!v-,!{O%e!s4'!|+$fO2S2gO2S2hO2S2!yt$jO2S2kO2!s$gS2lf0!#9r'Q1@Q1MQ!s:%!s1$11Q1CQ1L!s:&CQ1Lg00WW!yo$Q10!vd&!xp%!#7#$!#9y$`Q1!tv$mO2S2nO2S2o!sR+2o!su&!s1$!s`%2n!s:&!s1$!sn%2m!s:&!s1$!s|'!s:&`Q1jg00XjS2p!#@W0!w4$\g00Z?S2qQ1ug00ZYS2rQ1vQ1vO2S2sg00[9S2t!s9%!sX%O4S2uQ2uO3g00[YS2vQ2sQ2ug00\0S2w!s4$!sX&g00\P!|o/!zK1!#:n%S2xO1S2yO4S2zQ!sh1!#34%4S2{Q!t&4]c!t&4!{7$|O4S2}!sV5_6!sV1!s~$~!sN5`I!u&=!s%>W!s/32:O1!s$H4S30!uo4C!tG$[O1S3!sH$2!sH4KQ!vS$33g00a\S34Q2sO1S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<!x,$b<S3=!x,%O2O3Q!x:-bV!#5o/3>O3eO6g00d2S3?!sB,!y'&3!{G-u!vd%eHS3@!sE$iO2Q1PO3S3A!{h+g00ehS3B!}~$]g00fBS3CO2Q1VO2S3DQ!sA'Q2|O2Q1TO2S3EO2S3FO2S3GO2S3H!|/+3HQ11Q3AQ3G!s:%!s1%!t;%3F!|C+3F!sN$DQ3E!sN&DQ3Eg00g]!|+1!#HR&p,1n!#IQ,8!uW+Q1yg00i5!#H~,p,1nO4O3S3I!sM$!#?|5!s+$!#?r/3J!#4x$!s@%S3KO2S3LO2S3M!~h%3IQ3!#3s%!s1%!t%%3!#3s&!s1$11Q3JQ3K!sN&JQ3Kg00jI!#>`&!u''3@!#?D,mO2S3N!w`&OQ1!#4%%!s1$!so&OQ1og00k]!uZ&!v&%f5f6O5!s|$q!uW2!s|$!uV0P!#5#%qQ3P!u%&qQ3Pg00m:!w:;2HcO6!u%-6!#@r$3Q!t{$g00nO!#6Y02RQ2V!s1-!t7%!s1&!#5O22?Q1ig00odS3RQ1u!{Z%Q2{!{h,{Q3<O3Q!sE,z!sE3;O3Q2q!sE'{!sE3:O3Q!|i&{O2O3O3!sE0!|\%Q!|W0!#5@$!|W$!#Ae%!uv'!#Ah%!wp&S!sH$B!wq$!|2$2AQ!|H%2Q1UQ2?O2O2!sA,!|M%!#@[$?!#:m%3!|\$UO2S3!vI'@Q3V!sy$SQ3U!xl&!s1$!t;%3T!sN&!s1%!vq4CQ31!vM-uQ3!#3V+32!vl5!sE2;!sE0{!sE3:!sE0}!sE39!sE0~!sE38!sE/30!sE37!x8/32!sE36!x8+32!x8'!s$'!sM-!x@8CQ3!#I/%!#FA%!x@+C!x@/!#Cc&!#FL$3!|E$X!#Dd$3Y!xV,3X!xV0C!x9%Z!sD,!xY$2EO2S3[O2S3\O2S3]O2S3^!x+&DQ3^!sw$WQ3]!xT&!s1$11Q3YQ3\!s:&!s1$11Q3ZQ3[!s:&!s1%!xh4KQ2y!xh1!v7-3!xh6!sE1!xh4!sE1!xh4!sE1!xh4!sE1!xh4!sE17!sE02!sE36!y/03!sE35!y/,3!y/3!sO0!y18KQ2y!y1&L!y11K!y1/_!y1-!sY$2S3`!y1&a!y1-`!y10K!y1%b!sD,!y1%MO2S3cO2S3dO2S3eO2S3f!y1&LQ3f!sw$_Q3e!xa&!s1$11Q3aQ3d!s:&!s1$11Q3bQ3c!s:&bQ3cg010>S3gQ18p,1n!#V+&!#K7'3hO1S3iO2S3jQ1rg010_Q1=O1S3k!#;I$Q1>O2S3lg011DS3m!#8F+n!sG'6O2S3o!s4'!sB$p!s4&3QO2S3q!#Jr%3r!s/'sg0125S3tQ1bQ1fO2S3u!#Oe$Q1bO2S3v!su'fO2!s?'gO2!sf%!sl'w!sK'!sY$xg012]S3yg0139S3z!t&%f1O3pB0000i202HapB0120S3{Q3xQ3y!si'!t'/!sF$|Q!tl%2TO2S3}Q!ta+2T!ta+2U!ta3~!s|&!tL%2T!tL,!tF&40!tF0!sh0!sF$1!tF';O2S42!tF-;!tF,<!tF243!tF1;!tF54!tF1<!tF35Q3m!#?n146!v<'!#P/+47!s:'m!{A&PQ3NO2S48!t`19Q34g013]S4:O1g014IS4;Q!s3'iS4<Q1v!s3$5GS4=!s3+eS4>g016IS4?!s;'74S4@g017SS4AQ4Ag0183S4Bg018SS4CQ!sQ&Q4@Q!sG$Q!sB$97S4DQ1vg019bS4EQ1v!z_%4Fg01:ES4GQ!s<&PO2S4HO4g01:lS4IO7O6S4Jg01;L!t+,BO2S4Kg01;nS4Lf0f2Q3=g01<`S4Mg01=@S4!v'$OQ1uQ!s9%`f0f2O2Q4NO3dg01>L!t?%f1O3S4PO4S4Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!#4G%1r!#4?$4Rg01>kS4S!wC'Tf0i247__arith!s[$4S4Ui257__sat17!s:$5S4Vi26!s:&8!s:$6i27!s7&9!s7$7i28!s7%20!s7$8i29!s7&1!s7$9i2:!s7&2!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=4cstr!s4$=O!uI'3jQ18Q1;!uR$~!s5$!wv$WO2S4XQ3@!s9,YO2O3g01?HS4Z!s=%Q3kQ3lQ3nQ3sQ3uQ3wQ3{Q3|Q3}Q3~Q40Q41Q42Q43Q44Q!{Y%!sv+[!{4'jO2S4\Q!#4s'4YO2S4]!{E1^g01?oS4_!sg,`Q!s\0W!}Z3aQ46Q!{~$!{l$Q!{t&Q!{o&Q!{j&Q!{59Q!{0$Q4Hg01@`S4bQ4FO4Q4IO7Q4KQ4Q!yR%!yF%!y='!#67$!tl$cf0!xv'd!xk%!x]%!xR%!xG%!x<%!x1%!w~%!ws'>!x+&!s[%>i2?!s7&!sf%?!x5%S4e!#<,$4]Q1OQ4Y!tJ$O2g01AGS4f!#f>&4XO!#^^'r!s4$S4g!#<\+4X!s^$!{C&hO2!xFT4[Q4^Q4`Q!w;'p-0!#TO%!#TU%wQ4:g01AbS4ig01BNS4j!#30$C7S4k!s1&`S4lQ!s%'g01D?S4mO1O1S4nO1S4oO1S4pO2S4qQ!sf$Q!sa$Q4oO2S4r!s4'mO2S4sO3!zn$D^S4tO2!xu'O3Q!#5m+EJS4!#TX$1EhS4vQ1vf2O2S4wf1Q!s@$!yD'f4!s6;!s[$4O2S4xf3!sE'O4O4S4yO4O4Q!#6j+FFS4z!#6:9FjS4{!sB:GNS4|!sB7f6O6S4}!{%@g01H2S4~!wM$NO2S50Q!{4/O7S51g01HUS52Q4AO1Q!ts9!t4CI7S53!v1$!t:$1FO2S54!#8?%3iO2S55O3S56Q4GQ!sP$g01IZS57!s[$F!s^'!#k?%2S58O3S59Q50O3!}1'!tq^!#9q&mO2S5:g01J=S5;!tD'WQ3hO1S5<O2S5=!t=&S5>!t@gD!uH+?Q5;Q54!t,+@!t,,!sn?54!s^$9!wy'8!s$%!#47:i2@4__x1pB012@i2A4__x2!s4$Ai2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__p!s^%D!}z311f4Q1Of3!#3l%S5A!#;_&8f1!xP&B!#9F'f2O2f4O2O3Q12Q1m!|2$5C!s3$!v/%f3O2Q12f4!sW&5O2!#7j0!s+212@!s+$A!s+$B!s+$C!s+$Df0Q4]Q4Y!#B0+4Wp,1nf<f=p+01Cp,3Hn1O!#6k$4!#77R!#7+$!#6y-Q4fQ4gQ4hg01Jd!#;U%!uN&Q4e!#6@d!|C$!#:X2vQ1vf!y_$D!#:]+!zV9!yqL!}4'5?O3!y|$6!y|+!yv;!yn%!xh$!x;,0!#Ev%;!v$-O2Q5B!#Fx/@f0!#_%$!wU$2!wUkO5!tY-Q4W!#:b~KPS5EQ4sQ4iQ!#:c&L<S5F!s1&eS5G!sY$rO2Q4sO3S5H!#:L0lQ4pO1S5IO2S5J!sB'q!sE'nO2S5K!#SI%4t!#]a$!#:\2!#:,1!s632Q!#9t0!y=<1!#57_!#8?/W!#5='LQ55O3!#86'!y{-4O3S5M!#7yN!#7%a!#6q%L!#6q'N!{~I4F!s^$M!#6qI!{y%!#6a$!#6Y$!#6Q$!#6I8!#68-2Q3iO2!#65+1!#65'!#6'04!|n&r!sN&4!#6+m!#DT$Wf=f>p+01D!#6+ri2E2H!vN%Eg01MNS5O!uu$;Q4W!#ES%v!#Eg'f0!#Ef+i2F1z!vc$Fg01Ml!sV%!~;aV!uA_O3Q4Xg01NMQ1rQ4WO2O6O4O4i2G2H!#Ii$Gi2H1H!s1$HQ11Q1t!s+$s!#H@+!$-505P!#HI$5QO2S5RO2S5SeQ5S!sb&5R!#mI%!s1$!sp%5Q!s:&sQ5Qg01No!#VJ-!v=U!#M?$m!tg3T!#V{&!$$x+5U!#N2+5PO2S5V!#N5/5W!#N/bQ4bQ5:!#N&-!#UP$4OQ4PO!zL%!#N67mO2S5X!#N6&!s+$!ztY=ftg01PB!}g'!}a%mQ1;!zY&O!~N%FQ1bQ3=!{0&1b!#AO%O4O5Q!#sr5!vq$Y!#qu%1P\S5Z!$5:-fnf0O4!t<'wQ1yO1S5[Q21O3S5\Q5Z!$,K-Q!|P%3@Q18Q3QQ5YO2!|X1f0!ym&]!t{&!}&&P!|z/Q18f0!sc/P!uR+!sU:Q1P!#>&$!sU2!u~&PO2Q5Yf1O6Q3QfoO6!s\$y!sU$g01R4!ui/!#VBY!vq2^Q47!zS-YO2S5_!zS1`Q4_!s]3a!s]&2f!sR1b!{u&5TQ5WQ4U!y_^?i2I!#Tg%!s[%I!yv%O4O6f2!x[+2_Q18Q5[!$1N$5c!y6$RUQ2^Q1:!v?T5^Q5`Q5aQ!u@3_!~=3dQ!~+%2e!ux1e!{_'!s%$!~,4!#?O$!s+%xf2!#RR+S5ff!#E|&3O2S5g!#?gD!#?EE58Q5LO3S5hQ!#Nn+GO2S5i!#?&3!stF!s+%4Q!#Pm$j!t&$Q5;!s?-i!#@''!#>/T!vY012Q18f1f!xE$k!v2%l!s<%Q!s6%!sF%!#=b0!#=P7f0!$#8'!x5-!{8+6p+01AO!ze%!#=HdIi2J!zw&!s[%J!s+$=!#O3$2_Q24!#Ek$2rg01SnS5m!w<%!s-&O2S5n!yJ%!s-$2w!v,$6!s/'!u-'34!sU%3!#FW$1!#Xv$TXg01UGS5of0f1g01V6S5p!#H,$V`S5q!sj$FO2Q!s1&!#V1&O3S5rQ!sQ'WJ!x?$rg01X4!sN$mO2S5sO3Q5sO3S5tg01X^S5uQ!#gg,Y:Q!#5M%!#Jl%!#Bx%xg01YkS5vg01ZHS5wg01ZeS5xf1O:Q4;Q2rQ2r!tH%[FO2g01[n!v'&!uL$\V!t]$wg01]<S5y!t5:Q5vQ5wQ5xQ5of0Q5rO<Q!sSLtO<O4i2K3lm!#iA$K!#i~$O7i2L7fv_lis!#iK$Li2M8hyp!s8,M!#9q&yQ1{O3S5zeQ5zg01]i!s='vQ1!$4P'!$<k$!$BC$!#wH$!$Ls$!$Kh4!$KU$!$KJ$!$2-$q!#AG&!#AS'!#;;%f0O1Q!$Hw1!s;&!|R${Q!$Hb&!$HR$!$G\$!$+Y$!$+=$!$#K$!$F[$!$E}$!#yR$!$EV$!$E$$!$Du$!$DO$!$DD/!t9$!#dZ'5{!$DH'!$D=$!$C]/!sR/!u4$5{Q2_O3Q!$Agj!#<F&!#;fR!#x3$KO2S5|!#t}+1KO!#x$'a!sH,}!#jT15!#vP01K!#u036!#vP0!sh0!sF$1!#9x;5dQ5e!#\E3!#Sc+!#SX'Q!#f^+r!s/&5K!s/'F!s+$!#Si$!$?<?2x!$>g72!#T5,mO1O2S62O3Q!#gW$O3S6!s'$4Q!#g\0S65!#;H8!s+/vQ1vf6O2S66f6!#;^+f6Q4xO4f2!#TS13!sX&5O2S67O4O4f!#GT'!#<$a!#Qu$!#;r%IO2!#R]&68!#ST`:!s}-E!#da$69O2S6!#I#&S6;!#da`!#hw$ZO2S6<!t;,2YO2S6=!#g,gHQ4bQ6<!srg!#>r$6=!#X0%58g01^ES6>!t7$!#f|$bO2S6?g01^hS6@!$]B$3S6AO3S6BO3S6C!#g;/!t^D{!tuV!#XS$8!wj+DQ!#mg98O6S6E!#B0J4H!#iF06F!#Xv&!#XzVi2N4__x5!s4$Ni2O4__x6!s4$O!s+$D!#3B812!#gd%S6G!s3$m!s3%HQ12f5!#Y/$OQ1Pf6!#Y9%8f6Q1;f5Q5}O!#ht%S6I!#8&&!#Yf%!}}$Jf;!sZ&!sd$S6K!#Yh=!#YtHN!s+$O!#Z$'12p,1c!$2I%5<O1S6LO1S6MO2S6N!#Cr6Q!$GV%Q16fFp+01Sp+01mp+029p+02F!$D'$=!w4$!#D:e!s+$Ji2P!#D@%!s[%Pi2Q!s7%3!#Sx$!xX%=Q3og01_FS6OQ16!#:]&!$47%f1O3Q3r!#L6H|Q5~Q60Q!#9HX1!#9T=!#8N'!s%'5IO1S6PO1S6QO1S6RO1S6SO2S6T!sZ06QO2S6U!s:1PO2S6V!#:=&JQ64O3S6W!#f?,!#f=<!s+-66!#8_'9O2S6X!#9$-!s=$8O2S6Yf4!s5&:O2S6Z!#9,&!#9~37O2S6[f:!#9~,:Q!#9]$!#9QB6F!#6``FQ5;Q!#8a,\!#6c`i!su$>!vC$?Q6@Q2S!#6B$]!#7jg:!t,$!#8^&S6^!#8ae!#8g'!u,/1e!u,%_O3!#8k&iO2S6`!#Q7-!#;6%FO2S6a!sM'\O2S6bO3S6c!uig6c!t>$i!#<=g!tp%KO2S6d!#=G+3hO2S6e!#:s~7!uA$e!#?u&HO2S6fO3S6g!#@3,cO2S6h!tU'!v4A!#V^$!#}J'E!s%u69!#Ei7!s$HS6!yC$j!zf+k!#@Kg54Q6e!z?/6CQ6g!$&PL!x$:!#?E8<O6S6l!teB8!wM,!#;L$m!ui+n!t_/!tH96F!t,B4!~M$!#3A&S6o!#r<+!#@L^!#@D$!#@<$i2R4__x7!s4$Ri2S4__x8!s4$Si2T4__x9!s4$Ti2U5__x1!#Mt$U!#@u?!s%/2!#e]%S6!#c~$r!#8\$q!$&-$2U!#@D%mf;O2S6r!#SR&8f7Q1gO2!#4#%sQ18f;!#3e%t!#AT'<!s8&uf7!s:&Kf:!#Ru'1;f;f<O2f=!sC$f=Q!zW%v!sf+8f<O!t>';Q1;f9!#BH%Q1;f<f=!#R>$Q11fCQ12f:!xU$!t-,P!t;%2f:!u?$!#u<?!#BjlR!s+$S!s+$T!s+$U!#C&,!#DE&!%'s%6w!#Bw9AQ1>!#`7,4Q1^!#C1&@fGf~p+01T!#C5'6p+02>p+02?p+02C!#C?$E!z#$!#C?k!s+$P!s+$!#C%&11Q!$Oh%6!w%&eO!#YL'2Q1}Q2=O2S6x!s<+6x!wd$!#[Au5\!s2$2Q5cQ24O2S6yQ1!#Z~x5[O2S6z!t>-!u\${!sN$!#[$3!sT%|!s7$!#[#$cQ2_O3S6}Q2kO2S6~O2S70O2S71O2S72O2S73O2S74O2!s$[S75f0!w8&6O!#ln,!#Gh&6!#Gh~!#GhV6SO1S76O!uz$7!#G,+!#YG$!#F~$!se2!#G|'!#Gq'6VQ64!#GX7!#GZB:Q!#GP/6Yf:Q!#G<76[f4!#G2,3!#G2k!#F]a!#Cw%7O2S78!#::/!tGD!#F$meQ6_O3Q!#Eb&!#E>n78!srhd!#Wj/!#E$|58Q6fO3S79!v#$!#Dj'!#BNdj!#BC+!w<+!tB&LQ6AO3O3S7:Q79!#B\b!#BACL!uQ$!#B6&!#B3D!{#A!#[L$j!#H3G!u{%!{I+!#BZt!#BR$!#BJ$!#BB$!#B9P6pQ!#A}$5!#A}$!#As-8!#As+Q!#Af&6uf8!#A\'!}{$;!#9:&;!#A@$f=O2Q!#AU/9!#AU'<Q1;f:!#AU,9!#AU3;!#AU2Q18f:f;O2S7<!s{%7<!#A`~!#A`N!#AOA!#AF+!#AY'6fEfL!$9+$+01Yp+022p+02;!#AH$+02Dp+02H!#AR~!#AR1!w+&!#E\$Q1:!#AZ0!#?2$24O2S7=Q2>!s<%!s1$Q75f0!s1%g01`\S7>!$-j6!#=a&;O3S7?!#=d2!#r'/!#=p,!#=X?Q!$'/5!$I[D!}`A:Q!#f[/7!$J0+6F!$ISJmf0O2S7A!vr%f1O2S7B!z-/f0!$?+++01\!$IJk!xP/=!w@&!w3k!$_yT!tm5S7C!tp/O4Q2fQ7>!$0r-!yF3<O3S7D!yF~!yF`!$Fp%!yF,E!yFVr!yF%FQ!y<5!v6&fP!y9~lQ!v~%!wb5eQ2`!#8p$g01a=S7GQ5]O1S7H!#J?+3@f2f1O2!$=9&aVS7If2f3!#7?&S7JQ7I!$2/$!sZ,3!s5%PO3S7!#mv%Q7KQ7If3f4!sa'g01b6f2f1f0O3f1n20010!s#$12!s-%0!$v5&V1b!vs$Vi2W1!$v?$W!#:{%7HQ7J!vw-V!s+$W!};-!$D,,!z5'?O3S7L!z5i!$CbC>!#4WW4GQ4H!#?9&6S7M!$k&<!w<$1m!w6&NQ!$q<'7O!$D%e!yo6p+01IO4Q7I!%H_0g01bZ!#?^&!td%!wJ+;f0Q1mO2O3S7P!x0$FQ2af0!x2$P!wg3D!#Oy4!wdG!~m21!#OO,5E!$WA'c4S7Q!s1&]!s-%d>!$TX&7RQ5K!$%s%!s[+Q5JQ4rO3!#OV,!$Wo%7S!$W6%!#oyI!s+%5g!$j7-!s2/S7T!sA0!$Wl23!s65wO4!#O\F!z/Db!#5@-U!#NhC!$&Ua4Q4G!#JI&=Q5:!#J?K7!$`UI!#Mt%!uI,VO8S7W!#H]R!y^,1O!#>;%!#7}%3O2S7X!$Jx%2Q1;f3!{H&!#>f%!sG$Y!#Gn%4!$WAN!#8k-!#BN+fCfW!$f;$dO!}v%!~6k=i2X2Hq!uh$Xi2Y1!s1%Yf1f0O2i2Z1x!#7E/112Z000i2[2R!v^%[!s+$Ei2\2Hr!sc$\Q2bQ4f!#_H&2!#n?KW!%[v,!s5$2!%c$GO1S7Z!%eJ$7[!tAR!tJ5!s%JY!tdE!s$AS7\!u&&!#`6$!#b[4!#Mn$4Q1;p,1c!#Mn%S7^!%4e$7!%7q':Q18Q7^Q!%k'%7!%eW,7^Q6iO!%d:%7a!s?'?!#i]$7!%Xw$!#cS?!#cHF12Q7Z!%_0$7cQ!#cS1!sC&KO2S7dQ!#c^7!#Kj$7^O2S7eQ74O2S7fO2S7gO2S7!u1$!t}$jO2S7kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81!$jW+!#:;&>O3S82!#:>K!#c9JQ!#F?uH!#7}083!#6:'83!#5\BS84!#5M&!$X-%O!#L_&85!#4h-S86f0Q1Qp+02G!#FIw!#R-04fQ7[Q81!w^&!wQ~!wQoEQ1vQ7ZO2S87!#:808!#<9+88!#JuI7Zf!z]$9!s3&1!$sZ2!wV&?!wV~!wV/]Q80!wV~3g!$ZH18:Q7GQ4RO1S8;!#EC&!sH+!%7#&22O2Q5P!$b}$1000S8<Q4Z!#QH0=g01d\g01eBO2S8=Q4ceS8!~C$?Q11Q5VQ1OQ5!%45$O2S8@Q5ug01ehS8A!te3BeS8CQ8B!u$$!$_D/8DQ!tx,n!tx40O2Q5Y!tx/E!tx$!#Yb,!tb%F!tb$_!tb$!%4M&S8GQ5uQ8A!tB3HeS8IQ8H!t]1mO2S8JQ7GQ7NO1!tb:mQ!%s;/!sZ$KO2Q3N!ts/L!ts1mQ8=Q5XeO3S8MQ11Q48Q1OQ3N!#AP$2S8N!tw4!t$$OeS8PQ8O!tw$!%Ho%8Q!vP-6Q!%<E-!sI&O2Q3Q!t]/R!t]$6!vL,SQ11Q3q!tS$Q!vL+T!tS'!t8'UeS8VQ8U!~WXg01gBS8W!#G+U!$--'bO3S8XQ!$0|S!#?p'!#@KB6L!#?sD!s$7S8Y!$MB'!#58G\O2!#551Z!#IKD!#:7-ZO!#5[G!%fH%8f0!$'b$8[Q8Y!#gc%\f0!y3$85!s5&!#go4!#5{-6p+02SO!%Cp$4Q7]ei2]3H1!tB%]i2^3H1!tU%^i2_3H1!#S]$_i2`2H!#6;$`i2a2H!#6M$ai2b2H!#6_$bi2c2H!#6q$ci2d2H!#7'$di2e2H!#7=$ei2f2H!tM%fi2g2H!tH%g!s+$Ei2h!$E,%!sI%hi2i!s7&!sf%ii2j!s7&!t'%ji2k!s7&!tH%ki2l!s7&!te%li2m!s7&!u&%mi2n!s7&!uG%ni2o!s7%4!ud%oi2p!s7&!v&%pi2q!s7&!t~%qi2r!s7&!tx%ri2s!s7&!tx%si2t!s7&!tx%ti2u!s7&!tx%u!s+$=Q4fQ1_Q7~!#={~vQ!$l;<w!$Vw-S8\!#>;_!~8%!$P|+8]!{U,]!#QDH!t|&12Q8[!#_x$!$jH$!{c&^f!$jN7f0Q1^!{L&C!{G'!s+$!#>I{1`Q7}!w|~!w|9!wgb!%>M%!wg,_!wg,_!wgIS8`!wj+f0!wi&!#dG$!w^5S8af0Q14!wa&;!wa~!wa/jQ7|!wa~!way!$tR06_O3S8bQ!$JA058Q6b!#\1'S8c!x,,c!|nS!#ze$0!#{_,8^!|~'!}%&!s@+18f2!}8$!}3;QQ14p+02:!xP~!xP-7_Q7{!xP<!x8/!#pr[!#64C5gO4S8d!xcg4Q6BO3S8e!xX$!%9h'8f!xM,f!#`[Y!#>y&;f1!$^3&2!#6T-;f2!s>'3O2!#`7>6!#~=$!xU$T!%0\%!xU~!xU$`Q7z!xU~!xU+!x[?!%$i$!s1$67!%TW0!xja!$2s35L!#gP&iQ6AO3S8gO3!$4J+78O3!~Z-h!y3,h!$0GZ!ux3!yE&!#XK$i!~g&!#fr%!$-h+!%$E%!y]%5k!sM&3Q1;f4!#`G&8j!yr$!%NY$O!%$qA!s+$Nf0Q1>!y{&!$,=-p+02PO!yu%!z/~!z/$aQ7y!z/}!%J77Q!%J20Q4s!#qP%!%I6Aw!$a22!#p9%4!$sy$4!#q:+!$A3,!ztd!$se/WQ2YO1S8kO2S8l!zX+m!#pA`!$sp,28O2S8n!t$+o!t$D!$:d9}Q!$V@0!#7;D8eQ6j!#<j$8b!tO&!$:B]!$9v37XQ7YQ11f6Q12f3!$89'2Q18Q8j!#i@%!|e$gO!$8/:!|\=!$79:!|n&fTp+01a!$6Y$!|K%!|i~!|i$bQ7x!#Bs~!#4x0!$K>15KQ7S!$kZC!|a35gf5Q67O4f5!s>'xf5!#MF-p!|_G!{wE!{?]!{/@!#90$!%:O%8qQ!$FT=!#O=?!s`%j!{le!#9g7rf4O2S8rQ5C!#p-&;!$0J$!%Qq%f4!{t$!|+&;!$0'$!s9$!{{RN!#yg,!#`$,!$ZY/!|$'+02L!|$~!|$-1oQ7w!#lS~!#lSV!$#e,7@!#]>F!$>$%m!#ki6!$=},a!#ko~!#ko+1qQ7v!#3t~!#3t&!#Ol3d!#DCf!#Iy+s!#Cl+s!#Iy[8if2O2Q5l!#IV>!%DR;p+01S!#Ig~!#Ig+1sQ7u!{q~!{qY!$@]+7E!{qHF!#5-%!{q6!$-m&T!{n~!{n/tQ7t!vo~8`Q!#[%$p!#?E'nfX!#U[~!#U[+5\Q7s!#?8~!#?8?7Q!s+$R!$;7%sO3S8t!%>928u!$;&C67!#?8-!s20!%>425Q4x!$ce%!#V{$v!#aCb4GQ5!#>O&S8w!#?kB!$:kD!%=Z,8w!#>gou!%]/$5kO3Q6GQ6H!s9&3Q18f4f5O2S8x!#ux&!#>Pa20!$lu$fQ!#>L%!#>G~!#>G+6yQ7r!{7~!{72!%Gc78tO3S8y!{/4z!{/G!%F8,S8{!%FG/2!#Qb76Q66O4S8|!%Fg%!{B+!#QZ`!%E<&8kO1O2S8}!#<C/!#QT_8}!|C$j!srJ!|@Qs!$d5f!xU612f5!$Q0+f6!|T%!#:B$6O2S8~!#CB%6O2S90Q12Q8xf6!$BiN!|b/!s+$Of0Q2_!|k74Q22Q5[fOfP!|m'!|C%!|m~Q4fQ26Q7q!#;R~!#;R&}Q25fI!#;K~!#;K+2>Q7p!#t5~!#t5}!$op$!%=4-!#3s$91Q58!#cp+92!|0+92!#oLQf0Q18Q2<f1O2S9!&2U%1!s:&2O2S94!#o9925Q24f!#yC~!#yC,2@Q7o!zY~84Q86f0Q2?p+01H!#ER~!#ER+2BQ7n!#w,~!#w,}4!#vw+!#{s'95!zF,5!#vlTf0Q1iO2!$$c0i!#qF$!z@81^!wv&@!zC~!zC/DQ7m!zC~!zC+Cfz!z@~!z@-7cQ7l!uH~8:Q8<Q8?Q8@Q!$@]$8DQ8EQ8FQ8GQ!$?8$8JQ8LQ8MQ8NQ!$=Q$8QQ8RQ8SQ8TQ!$<<'!#yb<!#Aa%!s63!#B/'w!%vG-!#bmG!$<p^!&G{%!%pA$96!$<x+2|O2S97!#AN&88!$:lO!#CmWHQ4bQ!#m4'!#A}+8O8S9!#A~K!wD'!$;n+31O2S99!&f5$89!$;g%OQ1P!&Dg%Q7Z!#{t/!#AN7!$%M$2Cfyp+01G!$<&$!{Q%4Q7ce!s0$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$!$t#$!s\%!&\,$!$;=%!s+$!&[A$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!%rB$q!s+$!&Z9$s!s+$!%r/$!$9S,2JQ7k!|Ql!&cx%HO!&cu-HO!&cu'I!vs1!&cr0H!%mh2!&co0!sb/120!#9#~!#9#-!{j%!%3d5!#9\H!#A4-G!%:T%!sv/!#9^R99!#9W/2I!#9WACft!#9T~i2v!$Ad%!u2%vi2w!s7&!u=%w!s+$!z%%LQ7j!#9v~!#9v&Kfi!#9v~!#9v,dQ7i!#9v~!#9vo!#9y<!#9o/3Q7T!$q$>w!$/J0!#:-~!#:-'2y!#:-$:Q5;Q!#9{~!#9{9!#Vp%d!$Oi+!#DX'8!$pX\!#:1,2yO2S9;!#:164O2S9<Q9<!#:7%!$pPR2CQ1QQ2Kfhfu!#:H,!{o%4Q7d!#:H~!#:HnQQ7h!#:HrO!#:H/O!#:H+P!#:H>O!#:H@P!#:H~!#:H=:!#:HkN!#:Hf;!#:H0P!#:HAKfc!#Lv~!s+$v!s+$!#:2-RQ7g!#Qz~!#Qz|91Q54!#Qz3=!#4H+=!$IhU2<f0!#Qz+93!wx@5p+01M!#Qs~!#Qs,VQ7f!wo<!wc/!w{/!#y0~4BQ6!$1M+6o!#y0F12f0!%eZ&f1!'+c2@!vv$p+01L!#@N~!#@N,eQ74!vs<!v[/!{p<!vs?!%Mi5!#nO'6!$6j2S9>!#?}?!#Rn&5g!#vB-!%{$4!#vJ'!$7>%!$7%~!$7%1!}j?6aQ5!&1BN!#nb?7Q5;Q6a!srK!%Ua9!&1a;7O6!#95J!%U8$8!%wt&O!%TWf!%T96!$8L%2f4!$QU&7Zf5O!%RY'!&0i%5O2!%SI$!%Rl&5Q1;f6!$K;%!#Ao?!#Au7!s+$!#o\-Df0Q!&0J9!$Ap1!%Q_&?!$Az$!}V%!#yW~4fQ6zQ73!#yW~!#yWB5JQ8y!$A}3S9?!~9H!#y++8{!~9>6!$%T$9@f6!s@4!s6%66!$LB2!~`E!#J;Y5;Q!$LH'!#K/b5;!'2%,!}5N50!}5-S9A!tV`!#qr$!$Mu%9O2S9B!uUg58!&qk+9B!'&Xl!%Pi$!&CEg!$Pg$!x<58_!vv%C!#}RyQ1P!#tY$D!&bJ'f7!#KE112f1!#5F$u!$/;'6f7O2S9EO3Q8~Q9!sK$5!#}y$F!#5?cOf0!$/M%!#5B45[Q25f4fI!$/f+!#55~!#55+{Q72!#55~!#5531vQ!#4j:!s+-67f7!$/1,!s2/!$/=87Q6[!sO%x!#5>6!sR36!s{2!$bBl!$/`%!#Jn'LO3S9G!}Oh!$[H'ZO1O2S9!#6%$}!t&g9H!$0r|!#3$@jQ5;Q!v?+O!%nUmQ!z;812f6Q9!$RD%!~N$!~_&7Q18!$Rb$!$1_'!&0`&m!s0+8!~m%!#O>%7!#A7g!%lW%f0Q24!$1v95!$1v%C!$1x-!~I%!#P3~4fQ2XQ7!%@]}!%s%8!&Z]?67!#?p-S9I!#ws-!~V+8|!~2Q!$dpg!$PS+9J!suC!sHE!#?:E6f!#=<g!$2t$fQ8gO3S9KQ5!%~:~1!&X1'!&FQ'!&WkL!um$g01gfS9L!s7$h!%Z@-!#3E+!#3Ge!%z^96GQ7Y!#MQ%3!~w-8Q1;f7!$qC&9M!#Mb58O2!&WJ%f6Q1xQ18f7!%zo$mO2S9N!#3SE!#3YN!#Mp3!&W0%!#Mw'6Q1!#?U%W!#Mx0T!&W<w!s+$!#3h4]Q70!#3h~!#3h6!s%+!&5C2UQ6W!&U_H!#4#$!#4A$[f9!#Y7=66f9!&5O$!#rP&6Y!sW1O4S9O!#4Q~!#he+8!|>$Q!$hf/!#5Pe8!#47l!#4='!&5;/!$}F'6bO3S9P!#6h'Q!#4Pw!&Qf$hQ6aO3S9RQ5;!$/],!#D/@nQ!$l%/!v1h4Q6h!u~/9KQ9R!&O^y;O6!tbB!&[&$!&4@+S9S!#7eI!u3%!#7`$j!zH%!#z,%\!'A=$;Q!xI+!#7s-!#D>f!s+$!&3m-!&3gC2Q1rf8O2S9!';c$8f!#7Q$f6O2Q!%j^$!&NU$5!%6h%!$p[+9f:!#8;+;!$p[-8f5!&MJ$8Q18f9Q1;f8!%'p,:f;!%'p&1f?Q12f9!$zG09N!vK$!sc&\O!&3PR!#EeI!s+$!&3>-!$z}3!&MU2!#9S$Q!#9V-!#9S$R!#9S':p+02Lp+02P!#9X$A!x3$!#RC~4fQ6|Q6~!#RC~!#RC0!$ZW4!%+f:5Q5g!${0-!s=+9I!#_HH!#]/b!#\0,54!#\07!#ZA$!$b/h!#Z+$!&qM0!%tS+8!#Z,$!$bJ+2!$bB$!{1Y!#Yb%!#Y_61}f4!#Y]+!yt%!z@~!z@$}Q2k!z@~!z@3!$iz+!$i#bL!#Un~!#Un@4G!#Mg+!#8R^!v<3!z0'8i!$iN0Q18!%$v$f5!$iKj_!#Tf%P!$iK~!$iK31LQ2j!z+~!$wyXV!xg+7V!#}oHQ1K!&$c'K!$x$6!#9r%p+02K!#}u~!#}u+2bQ2iQ2`!v|&!&6hM!$?H~!$?H@!s%+!&350Q!&{M-4q!$3c$!&2t'!'cL06RO2S9U!$w-26UO3S9V!s=35JO3Q4rO!+8$&!%Ad$!t&+!se,TO3!s:&9V!sW&!#uO,!tQ'!'8S/mO2Q!'7i$!sr177!s:+!u%%76O2!t''U!tB-VO!+9k-!&58&O2!&5<J!#v0+f!'8;$!#\i3!#vD,8|!#vx'O!#v,Z7M!#XiK!'eZ15:!#gZ+!$qN$O3Q6<!'L_-!#>|B!s=:J!ta[4FQ50O3!#uc&GO2S9W!t_N!&7dD!t_@9W!&?d/!srC!#Sxa6<!t<9!&7Q&!#LGdQ!~C57O!#;#%!%v,+f6!$=~$!#:t&Q4T!#BU,!'h1%6O!%O`$!sJ'!&8b$!$tp-1PO3S9XQ8~Q9XQ90Q7;!#Bz=!#K?Uf0Q8KQ20Q5Y!#<;+3N!#<>'f6f9fLf_fap+01ep+01n!#]:&Q2aei2x3H1!$;B$x!s+$!$Ghd!#9@w!$E~$Q4fQ2cQ2h!#^;~!#^;6!$7}4w!#jV0!#KE$!$7G~!$7GG!#iZ%!',nK!sr?7:!#iLf5N!#hz0!$$V$O!#h>~!#L|+!}V$Q!'@J$6Jf:O2Q!$#|f!s+$!$6C<!'?d&!#gQ'!#gL3!#t6~!#t6+dQ2g!#gL~!#gLH6W!#gA:!#f>f!|>E!#ct~58Q6hO3S9YQ!$@Z/!#;&@a!#ctoj!#ci0Y!#ciK!#b`Kj!#bB;!#b@~!#b@9!#b6%m!&nT'8Q!'Kw$!%q}-4!#b;34f8!$B4'f9!#b;,8xQ18Q9MQ1;f5f9!#b#+>Q12f8!#b#,9E!#tb%!#awN!#aqk!%Tv1!#aq+!&n$,T!#al<@!w_$!#3x~4fQ2eQ2f!#SL~!#SLV!'$o,!&e~DS9Z!}Y$p!&ew1S9[f0Q22fA!#S;~!#S;%!v_}9ZQ!u?%0fB!u?~!u?&!$F3&!s$kQ75ei2y3R!$qL%y!s+$G!s+$Hi2z2Q!'Xj$zi2{2_H!s2${!&W\$!&WW'10121!&gv&212!sL&i2|2Q!+C,$|!sXCi2}3HAB!s3$}Q1{f0!%qm%Hi2~2Q!#Gs$~i302Q!tv$30i312Q!z+$31i322R!v{$32i332U!z8$33i342U2!s2$4!tP?012Hi352U1!sR$5!sR=i361U!t7$6i373GS!v<$37i383_H!sq$38!se'11!t9;93GS!tr%9!t:+!sS:!w82!sy<:3GS!u5%:!sS?!vq$3;3GD!u0%;!u%1!t-=<3GD!u%%<!u%k=3GD!u%%=!u%C!tt%i3>3GT!tT%>!tTk?3GT!tT%?!vWE@2X!yf%@i3A2X!s^%A!{DD3B2M!z^%Bi3C2R!{|$3Ci3D2R!uE%D!sjEE2R!tJ%E!u1$[!sXEF2F!zQ%Fi3G1F!s1$G!{oEH3R16!sS$H!sSC!w'2!tX<I3_H!u3%Ii3J3PG!ux%J!s`'!|9=K3_H!w,%K!sSC!sL$8!y-e!u%%L2P!ts%Li3M2P!wm%M!yfEN2P!u`%N!sREO2P!uR%O!v#EP2P!x;%P!u2EQ2S!u2%Qi3R2!#3q%R!xhES2S!u2%S!sRET2!#3v%T!t^Co").
Qed.

Lemma sa_disj :
  (T + 4096 <= 0x10000 \/ SEGTOP_A <= T) /\ (T + 4096 <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= T)
  /\ (DNB + 2 ^ 20 <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= DNB) /\ (SSB + 2 ^ 23 <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= SSB)
  /\ (T + 4096 <= PRB \/ PRB + 0x2000011000 <= T) /\ (T + 4096 <= DNB \/ DNB + 2 ^ 20 <= T) /\ (T + 4096 <= SSB \/ SSB + 2 ^ 23 <= T)
  /\ (PRB + 0x2000011000 <= DNB \/ DNB + 2 ^ 20 <= PRB) /\ (PRB + 0x2000011000 <= SSB \/ SSB + 2 ^ 23 <= PRB).
Proof.
  pose proof (geo_grant Σ m HA T 4096 ltac:(unfold startup_grants; right; right; left; reflexivity)) as (_ & _ & _ & GT4 & GT5).
  pose proof (geo_grant Σ m HA DNB 0x100000 ltac:(unfold startup_grants; do 6 right; left; reflexivity)) as (_ & _ & _ & GD4 & _).
  pose proof (geo_grant Σ m HA SSB 0x800000 ltac:(unfold startup_grants; do 7 right; left; reflexivity)) as (_ & _ & _ & GS4 & _).
  pose proof (geo_apart Σ m HA 0 2 _ _ ltac:(lia) eq_refl eq_refl) as A02. pose proof (geo_apart Σ m HA 2 6 _ _ ltac:(lia) eq_refl eq_refl) as A26.
  pose proof (geo_apart Σ m HA 2 7 _ _ ltac:(lia) eq_refl eq_refl) as A27. pose proof (geo_apart Σ m HA 0 6 _ _ ltac:(lia) eq_refl eq_refl) as A06.
  pose proof (geo_apart Σ m HA 0 7 _ _ ltac:(lia) eq_refl eq_refl) as A07. cbn [fst snd] in *. unfold apart in *.
  split; [exact GT5|]. split; [exact GT4|]. split; [exact GD4|]. split; [exact GS4|]. split; [lia|]. split; [exact A26|]. split; [exact A27|].
  split; [exact A06 | exact A07].
Qed.

Ltac geo := pose proof sa_geo as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & K13 & K14 & K15 & K16 & K17 & K18 & K19 & K20
  & K21 & K22 & K23 & K24 & K25 & K26 & K27 & K28 & K29 & K30 & K31 & K32 & K33 & K34 & K35 & K36 & K37 & K38 & K39 & K40 & K41);
  pose proof sa_disj as (T5 & T4 & D4 & S4 & ATP & ATD & ATS & APD & APS).

Ltac dj := unfold fa, RIS_of in *; unfold SEGTOP_A, SHB, K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi, rb, kUserCap, kFaCap, apart in *; lia.
Ltac w7 t1 t2 t3 t4 t5 t6 t7 := unfold W_A1; cbn [disjoint_from];
  split; [t1|]; split; [t2|]; split; [t3|]; split; [t4|]; split; [t5|]; split; [t6|]; split; [t7 | exact I].

Lemma sa_apart : forall j j' g1 g2, j <> j' -> nth_error (startup_grants L) j = Some g1 -> nth_error (startup_grants L) j' = Some g2 ->
  apart (fst g1) (snd g1) (fst g2) (snd g2).
Proof.
  intros j j' g1 g2 Hne H1 H2. destruct (Nat.lt_ge_cases j j') as [Hl|Hl]; [exact (geo_apart Σ m HA j j' g1 g2 Hl H1 H2)|].
  pose proof (geo_apart Σ m HA j' j g2 g1 ltac:(lia) H2 H1) as X. unfold apart in *. lia.
Qed.

Lemma sa_img : forall a k, 0x10000 <= a -> a + k <= SEGTOP_A -> disjoint_from IZ_A a k -> disjoint_from W a k.
Proof.
  intros a k H1 H2 HZ. geo. cbn [IZ_A disjoint_from] in HZ. destruct HZ as [HZ _].
  w7 ltac:(clear - H1 H2 T5; dj) ltac:(clear - HZ; dj) ltac:(clear - H2 K22; dj) ltac:(clear - H2 K25; dj)
     ltac:(clear - H2 K2 K32; dj) ltac:(clear - H2 K30; dj) ltac:(clear - H2 K27 Hsp; dj).
Qed.

Lemma sa_Tz : forall a k, T <= a -> a + k <= T + 4096 -> disjoint_from TZ a k -> disjoint_from W a k.
Proof.
  intros a k H1 H2 HZ. geo. cbn [disjoint_from] in HZ. destruct HZ as [HZ _].
  w7 ltac:(clear - HZ; dj) ltac:(clear - H1 H2 T5; dj) ltac:(clear - H1 H2 ATD; dj) ltac:(clear - H1 H2 ATS; dj)
     ltac:(clear - H1 H2 ATP K32 K33; dj) ltac:(clear - H1 H2 T4 K30 K31 K40; dj) ltac:(clear - H2 K20 Hsp; dj).
Qed.

Lemma sa_grant : forall j b gn a k, nth_error (startup_grants L) j = Some (b, gn) -> (j = 1 \/ j = 3 \/ j = 4 \/ j = 5)%nat ->
  b <= a -> a + k <= b + gn -> disjoint_from W a k.
Proof.
  intros j b gn a k Hj Hjr H1 H2. geo. pose proof (geo_grant Σ m HA b gn (nth_error_In _ _ Hj)) as (B1 & B2 & B3 & B4 & B5).
  assert (Hj2 : j <> 2%nat) by (clear - Hjr; lia). assert (Hj0 : j <> 0%nat) by (clear - Hjr; lia).
  assert (Hj6 : j <> 6%nat) by (clear - Hjr; lia). assert (Hj7 : j <> 7%nat) by (clear - Hjr; lia).
  pose proof (sa_apart j 2 (b, gn) (T, 4096) Hj2 Hj eq_refl) as HT1. pose proof (sa_apart j 0 (b, gn) (PRB, 0x2000011000) Hj0 Hj eq_refl) as HT2.
  pose proof (sa_apart j 6 (b, gn) (DNB, 0x100000) Hj6 Hj eq_refl) as HT3. pose proof (sa_apart j 7 (b, gn) (SSB, 0x800000) Hj7 Hj eq_refl) as HT4.
  cbn [fst snd] in HT1, HT2, HT3, HT4.
  w7 ltac:(clear - H1 H2 HT1; dj) ltac:(clear - H1 H2 B1 B5; dj) ltac:(clear - H1 H2 HT3; dj) ltac:(clear - H1 H2 HT4; dj)
     ltac:(clear - H1 H2 HT2 K32 K33; dj) ltac:(clear - H1 H2 B1 B4 K30 K31 K40; dj) ltac:(clear - H2 B3 Hsp; dj).
Qed.

Lemma sa_ris : forall a k, RIS_of SB <= a -> a + k <= RIS_of SB + 4096 -> disjoint_from W a k.
Proof.
  intros a k H1 H2. geo.
  w7 ltac:(clear - H1 H2 ATP K5 K6; dj) ltac:(clear - H1 K2 K5; dj) ltac:(clear - H1 H2 APD K5 K6; dj) ltac:(clear - H1 H2 APS K5 K6; dj)
     ltac:(clear - H1 K8 K9 K10 K12 K13; dj) ltac:(clear - H1 K3 K5 K31; dj) ltac:(clear - H2 K4 K6 Hsp; dj).
Qed.

Lemma sa_fa : forall c' a k, 1 <= c' <= 31 -> fa SB c' <= a -> a + k <= fa SB c' + kFaCap -> disjoint_from W a k.
Proof.
  intros c' a k Hc' H1 H2. geo.
  w7 ltac:(clear - Hc' H1 H2 ATP K5 K6; dj) ltac:(clear - Hc' H1 K2 K5; dj) ltac:(clear - Hc' H1 H2 APD K5 K6; dj) ltac:(clear - Hc' H1 H2 APS K5 K6; dj)
     ltac:(clear - Hc Hc' H1 H2 K7 K8 K10 K11 K12 K13; dj) ltac:(clear - Hc' H1 K3 K5 K31; dj) ltac:(clear - Hc' H2 K4 K6 Hsp; dj).
Qed.

Lemma sa_slot : forall c' i' st a k, 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i' = Some st -> ~ In (c', i') D ->
  p_abeg SB c' i' <= a -> a + k <= p_abeg SB c' i' + ClassSize c' -> disjoint_from W a k.
Proof.
  intros c' i' st a k Hc' Hn' HD H1 H2. geo.
  assert (Hne : c <> c' \/ i <> i') by (destruct (Z.eq_dec c c') as [<-|X]; [right; intros <-; apply HD; left; reflexivity | left; exact X]).
  pose proof (slot_apart Σ m HA c i c' i' _ _ Hc Hc' Hn Hn' Hne) as Y.
  pose proof (fk_slot Σ (geo_of_ART Σ m HA) c' i' _ Hc' Hn') as (Z1 & Z2 & Z3 & Z4).
  assert (Z5 : PRB <= p_abeg SB c' i' /\ p_abeg SB c' i' + ClassSize c' <= PRB + 0x2000011000) by (clear - Hc' Z1 Z2 Z3 K5 K6; unfold rb, kUserCap in *; lia). destruct Z5 as (Z5 & Z6).
  w7 ltac:(clear - H1 H2 ATP Z5 Z6; dj) ltac:(clear - H1 K2 Z5; dj) ltac:(clear - H1 H2 APD Z5 Z6; dj) ltac:(clear - H1 H2 APS Z5 Z6; dj)
     ltac:(clear - H1 H2 Y K11 K12 K13; dj) ltac:(clear - H1 K3 Z5 K31; dj) ltac:(clear - H2 K4 Z6 Hsp; dj).
Qed.

Lemma sa_shad_slot : forall c' i' st a k, 1 <= c' <= 31 -> nth_error (r_st (pr Σ c')) i' = Some st -> ~ In (c', i') D ->
  shad (p_abeg SB c' i') <= a -> a + k <= shad (p_abeg SB c' i' + ClassSize c') -> disjoint_from W a k.
Proof.
  intros c' i' st a k Hc' Hn' HD H1 H2. geo.
  assert (Hne : c <> c' \/ i <> i') by (destruct (Z.eq_dec c c') as [<-|X]; [right; intros <-; apply HD; left; reflexivity | left; exact X]).
  pose proof (slot_apart Σ m HA c i c' i' _ _ Hc Hc' Hn Hn' Hne) as Y.
  pose proof (fk_slot Σ (geo_of_ART Σ m HA) c' i' _ Hc' Hn') as (Z1 & Z2 & Z3 & Z4).
  assert (Ysh : shad (p_abeg SB c' i' + ClassSize c') <= shad AB \/ shad (AB + S) <= shad (p_abeg SB c' i')) by (destruct Y as [Y|Y]; [right | left]; apply fk_shad_mono; exact Y).
  pose proof (shad_lo (p_abeg SB c' i') ltac:(clear - Hc' Z1 K1 K5; unfold rb in *; lia)) as Q1.
  pose proof (shad_hi (p_abeg SB c' i' + ClassSize c') ltac:(clear - Hc' Z1 Z2 Z3 K4 K5 K6 K28; unfold rb, kUserCap in *; lia)) as Q2.
  w7 ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 Q1; dj) ltac:(clear - H1 H2 D4 Q1 Q2; dj) ltac:(clear - H1 H2 S4 Q1 Q2; dj)
     ltac:(clear - H2 K3 K32 Q2; dj) ltac:(clear - H1 H2 Ysh K16 K34; dj) ltac:(clear - H2 Q2 K27 Hsp; dj).
Qed.

Lemma sa_shad_reg : forall c' a k, 1 <= c' <= 31 -> shad (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) <= a ->
  a + k <= shad (rb SB c' + 2 ^ 32) -> disjoint_from W a k.
Proof.
  intros c' a k Hc' H1 H2. geo.
  assert (Hau : 0 <= ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) by (clear - Hc'; apply Z.mul_nonneg_nonneg; pose proof (ClassSize_range c' Hc'); lia).
  assert (Hr : shad (rb SB c' + 2 ^ 32) <= shad AB \/ shad (AB + S) <= shad (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c'))))).
  { destruct (Z.eq_dec c' c) as [->|X]; [right; apply fk_shad_mono; clear - K8; lia|].
    assert (c' < c \/ c < c') by (clear - X; lia). destruct H; [left | right]; apply fk_shad_mono; clear - H K7 K8 K10 Hau; unfold rb, kUserCap in *; lia. }
  pose proof (shad_lo (rb SB c' + ClassSize c' * Z.of_nat (length (r_st (pr Σ c')))) ltac:(clear - Hc' Hau K1 K5; unfold rb in *; lia)) as Q1.
  pose proof (shad_hi (rb SB c' + 2 ^ 32) ltac:(clear - Hc' K4 K5 K6 K28; unfold rb in *; lia)) as Q2.
  w7 ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 Q1; dj) ltac:(clear - H1 H2 D4 Q1 Q2; dj) ltac:(clear - H1 H2 S4 Q1 Q2; dj)
     ltac:(clear - H2 K3 K32 Q2; dj) ltac:(clear - H1 H2 Hr K16 K34; dj) ltac:(clear - H2 Q2 K27 Hsp; dj).
Qed.

Lemma sa_shad_app : forall lo hi a k, 0 <= lo -> hi <= 2 ^ 47 -> (hi <= PRB \/ PRB + 0x2000011000 <= lo) ->
  (forall k' s', nth_error (sec Σ) k' = Some s' -> In k' [] -> hi <= s_mb s' \/ s_mb s' + smsz (s_n s') <= lo) ->
  shad lo <= a -> a + k <= shad hi -> disjoint_from W a k.
Proof.
  intros lo hi a k H0 H47 Hoff _ H1 H2. geo.
  assert (Hr : shad hi <= shad AB \/ shad (AB + S) <= shad lo).
  { destruct Hoff as [Ho|Ho]; [left | right]; apply fk_shad_mono; clear - Ho Hc K5 K6 K7 K8 K9 K10; unfold rb, kUserCap in *; lia. }
  pose proof (shad_lo lo H0) as Q1. pose proof (shad_hi hi H47) as Q2.
  w7 ltac:(clear - H1 H2 T4 Q1 Q2; dj) ltac:(clear - H1 Q1; dj) ltac:(clear - H1 H2 D4 Q1 Q2; dj) ltac:(clear - H1 H2 S4 Q1 Q2; dj)
     ltac:(clear - H2 K3 K32 Q2; dj) ltac:(clear - H1 H2 Hr K16 K34; dj) ltac:(clear - H2 Q2 K27 Hsp; dj).
Qed.

Lemma sa_secmap : forall k s a k', nth_error (sec Σ) k = Some s -> ~ In k [] -> s_mb s <= a -> a + k' <= s_mb s + smsz (s_n s) ->
  disjoint_from W a k'.
Proof.
  intros k s a k' Hk _ H1 H2. geo. pose proof (fk_map Σ (geo_of_ART Σ m HA) k s Hk) as (Hn' & Y1 & Y3 & Y5 & Yp & _ & YG & _).
  pose proof (proj1 (Forall_forall _ _) YG (T, 4096) ltac:(unfold startup_grants; right; right; left; reflexivity)) as YT.
  pose proof (proj1 (Forall_forall _ _) YG (DNB, 0x100000) ltac:(unfold startup_grants; do 6 right; left; reflexivity)) as YD.
  pose proof (proj1 (Forall_forall _ _) YG (SSB, 0x800000) ltac:(unfold startup_grants; do 7 right; left; reflexivity)) as YS.
  pose proof (geo_wf Σ m HA) as (_ & _ & _ & HS & _). destruct HS as (_ & _ & _ & HSF & _).
  pose proof (proj1 (Forall_forall _ _) HSF s (nth_error_In _ _ Hk)) as (_ & (_ & _ & _ & Y4 & _) & _).
  cbn [fst snd] in *.
  w7 ltac:(clear - H1 H2 YT; dj) ltac:(clear - H1 H2 Y5 Y1; dj) ltac:(clear - H1 H2 YD; dj) ltac:(clear - H1 H2 YS; dj)
     ltac:(clear - H1 H2 Yp K32 K33; dj) ltac:(clear - H1 H2 Y1 Y4 K30 K31 K40; dj) ltac:(clear - H2 Y3 Hsp; dj).
Qed.

Lemma sa_stack : forall a k, usp <= a -> a + k <= USTACK_TOP -> disjoint_from W a k.
Proof.
  intros a k H1 H2. geo.
  w7 ltac:(clear - H1 K20 Hsp; dj) ltac:(clear - H1 K27 Hsp; dj) ltac:(clear - H1 K23 Hsp; dj) ltac:(clear - H1 K26 Hsp; dj)
     ltac:(clear - H1 K4 K33 Hsp; dj) ltac:(clear - H1 K31 K27 Hsp; dj) ltac:(clear - H1; dj).
Qed.

Lemma sa_lch : 16 < rz_size n -> disjoint_from W AB 16.
Proof.
  intros Hr. geo. pose proof (K37 Hr) as R32.
  w7 ltac:(clear - ATP K38 K39 K36; dj) ltac:(clear - K2 K38; dj) ltac:(clear - APD K38 K39 K36; dj)
     ltac:(clear - APS K38 K39 K36; dj) ltac:(clear - R32; dj) ltac:(clear - K3 K38 K31; dj) ltac:(clear - K4 K39 K36 Hsp; dj).
Qed.

Lemma sa_sh1 : disjoint_from W (shad AB) (rz_size n / 8).
Proof.
  geo. pose proof (Z.div_pos (rz_size n) 8 ltac:(clear - K11; lia) ltac:(clear; lia)).
  w7 ltac:(clear - T4 K17 K15 K31 K40; dj) ltac:(clear - K17; dj) ltac:(clear - D4 K17 K15 K31 K40; dj) ltac:(clear - S4 K17 K15 K31 K40; dj)
     ltac:(clear - K3 K32 K15 K31 K40; dj) ltac:(clear - K15; dj) ltac:(clear - K27 K15 K31 K40 Hsp; dj).
Qed.

Lemma sa_sh3 : disjoint_from W (shad (AB + rz_size n + ru8 n)) ((S - rz_size n - ru8 n) / 8).
Proof.
  geo. pose proof (Z.div_pos (S - rz_size n - ru8 n) 8 ltac:(clear - K12; lia) ltac:(clear; lia)).
  pose proof (fk_shad_le2 (AB + rz_size n + ru8 n) (S - rz_size n - ru8 n) ltac:(clear - Hc K1 K5 K7 K11 K13; unfold rb in *; lia) ltac:(clear - K12; lia)) as E.
  replace (AB + rz_size n + ru8 n + (S - rz_size n - ru8 n)) with (AB + S) in E by ring.
  w7 ltac:(clear - T4 K30 K35 K40 K18 E; dj) ltac:(clear - K30 K35 K40; dj) ltac:(clear - D4 K30 K35 K40 K18 E; dj) ltac:(clear - S4 K30 K35 K40 K18 E; dj)
     ltac:(clear - K3 K32 K18 E; dj) ltac:(clear - K35; dj) ltac:(clear - K27 K18 E Hsp; dj).
Qed.

Lemma reg_rep_upd : forall SB' c' r i' st (m' : mem), reg_rep SB' c' r m' -> reg_rep SB' c' (upd_reg r i' st) m'.
Proof. intros SB' c' r i' st m' H. unfold reg_rep, upd_reg in *. cbn [r_muser r_mfa r_st r_fl]. rewrite upd_length. exact H. Qed.

Lemma sa_client : forall x, aclient (live_remove (AB + rz_size n) (live Σ)) (frames Σ) usp x -> outside W x.
Proof.
  intros x Hx. apply (kv_client Σ W D [] IZ_A usp (geo_of_ART Σ m HA) sa_img sa_grant sa_slot sa_shad_app sa_secmap sa_stack
                        (dsjb_all IZ_A CLIENT_STATIC ltac:(vm_compute; reflexivity)) (live_remove (AB + rz_size n) (live Σ))); [|exact Hx].
  intros p' n' Hin. apply live_remove_In in Hin as (Hin & Hne). cbn [fst] in Hne.
  pose proof (ART_wf Σ m HA) as (_ & _ & HV & _). destruct HV as (_ & _ & V3 & _).
  destruct (V3 p' n' Hin) as [(c' & i' & Hc' & Hn' & ->)|(s & Hs & Hq & Hsn & ->)].
  + left. exists c', i'. split; [exact Hc'|]. split; [exact Hn'|]. split; [reflexivity|].
    intros [E|[]]. injection E as <- <-. rewrite Hn in Hn'. injection Hn' as <-. exact (Hne eq_refl).
  + right. destruct (In_nth_error _ _ Hs) as (k & Hk). exists k, s. split; [exact Hk|]. split; [exact Hq|]. split; [exact Hsn|].
    split; [reflexivity | intros []].
Qed.

Lemma sa_consts : forall (m' : mem), munch W m m' -> wmono bsegs m m' -> consts_rep L m'.
Proof.
  intros m' MU WM. apply (consts_rep_frame L m m' (ART_consts Σ m HA)); [|exact WM].
  intros a Ha. apply MU. destruct (Z.eq_dec (bv_unsigned a) (T + 0xc60)) as [E|NE].
  + apply (disjoint_outside W (T + 0xc60) 1); [|lia]. apply sa_Tz; [lia | lia|]. cbn. split; [lia | exact I].
  + apply (kv_consts Σ W TZ IZ_A sa_img sa_Tz sa_grant); [apply dsjb_all; vm_compute; reflexivity | cbn; split; [lia | exact I] | exact Ha | exact NE].
Qed.

Theorem segA_ART : forall (m' : mem) (D' : depot), munch W m m' -> wmono bsegs m m' -> qhdr3 m' M n ->
  rw_cells bsegs m' (shad (M + 16)) [CB (Z.to_nat (ru8 n / 8)) (repeat (Z_to_bv 8 253) (Z.to_nat (ru8 n / 8)))] ->
  depot_rep D' (DEP_BK (hash_of (d_hs (dep Σ)) 1)) DNB SSB m' -> depot_ok D' DNB SSB (l_ACEIL L) -> dep_inv D' ->
  hash_of (d_hs D') 1 = hash_of (d_hs (dep Σ)) 1 ->
  ARTc (free_p Σ c i n (AB + rz_size n) D') m'.
Proof.
  intros m' D' MU WM HQ SH DR Dok Dinv Dh.
  assert (HDS : forall k s, nth_error (sec Σ) k = Some s -> ~ In k []) by (intros k s _ []).
  pose proof (kv_reg Σ W [] (geo_of_ART Σ m HA) (ris_of_whole SB W [] sa_ris) (fun c0 a k Hc0 _ => sa_fa c0 a k Hc0)
                (fun c0 a k Hc0 _ => sa_shad_reg c0 a k Hc0)) as KR.
  pose proof (kv_pchunk Σ W [(c, i)] (geo_of_ART Σ m HA) sa_slot sa_shad_slot) as KP.
  pose proof (kv_schunk Σ W [] (geo_of_ART Σ m HA) sa_shad_app sa_secmap) as KS.
  apply ARTc_intro; cbn [lay pr ca ca_init sec sec_nres aw ql qg dep fs0 fs2 fs4 ia_init credit live frames free_p].
  - exact (sa_consts m' MU WM).
  - intros c' Hc'. unfold free_p. cbn [pr]. destruct (Z.eqb_spec c' c) as [->|Hcc].
    + apply reg_rep_upd. exact (reg_rep_transport W _ c _ m m' (ART_prim Σ m HA c Hc) MU WM (KR c Hc ltac:(intros []))).
    + exact (reg_rep_transport W _ c' _ m m' (ART_prim Σ m HA c' Hc') MU WM (KR c' Hc' ltac:(intros []))).
  - intros c' Hc'. exact (pclass_rep_transport W _ c' _ _ m m' (ART_cache Σ m HA c' Hc') MU WM
                           (kv_pclass Σ W TZ sa_Tz c' Hc' ltac:(cbn; split; [unfold pc_addr; lia | exact I]))).
  - destruct (ART_chunk Σ m HA) as [P Sc]. split.
    + intros c' i' st Hc' Hn'. unfold free_p in Hn'. cbn [pr] in Hn'. destruct (Z.eqb_spec c' c) as [->|Hcc].
      * unfold upd_reg in Hn'. cbn [r_st] in Hn'. rewrite nth_error_upd_ck in Hn'. destruct (Nat.eqb_spec i i') as [<-|Hii].
        -- destruct (Nat.ltb_spec i (length (r_st (pr Σ c)))); [injection Hn' as <- | discriminate].
           (* the quarantined chunk *)
           destruct (P c i (CkAlloc n) Hc Hn) as (Wr & _ & Hl & B1 & B2). geo.
           split; [exact (wr_at_wmono m m' _ _ Wr WM)|]. split; [exact HQ|]. split.
           { intros Hr. pose proof (Hl Hr) as X. unfold lch in *. apply (rw_cells_transport bsegs W m m' _ _ X MU WM).
             cbn [cells_size csize Nat.add]. exact (sa_lch Hr). }
           unfold pshadow_quar, pshadow_alloc in *. apply bytes_at_app. split.
           { apply bytes_at_app in B1 as [B1 _]. apply (bytes_at_transport bsegs W m m' _ _ B1 MU). rewrite farun_lenZ by (apply Z.div_pos; lia). exact sa_sh1. }
           rewrite farun_lenZ by (apply Z.div_pos; lia). rewrite <- K15. apply bytes_at_app. split.
           { destruct SH as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. unfold fdrun. exact Hb. }
           rewrite fdrun_lenZ by (apply Z.div_pos; lia). rewrite K35.
           apply (bytes_at_transport bsegs W m m' _ _ B2 MU). rewrite farun_lenZ by (apply Z.div_pos; lia). exact sa_sh3.
        -- exact (pchunk_transport W _ c i' st m m' (P c i' st Hc Hn') MU WM (KP c i' st Hc Hn' ltac:(intros [E|[]]; injection E as E2; exact (Hii E2)))).
      * exact (pchunk_transport W _ c' i' st m m' (P c' i' st Hc' Hn') MU WM (KP c' i' st Hc' Hn' ltac:(intros [E|[]]; injection E as E1 E2; exact (Hcc (eq_sym E1))))).
    + intros k s Hk. exact (schunk_transport W k s m m' (Sc k s Hk) MU WM (KS k s Hk (HDS k s Hk))).
  - exact (sec_rep_transport W Σ m m' (ART_sec Σ m HA) MU WM (kv_sec Σ W IZ_A (geo_of_ART Σ m HA) sa_img sa_grant ltac:(apply dsjb_all'; vm_compute; reflexivity))).
  - exact (quar_rep_transport W Σ m m' (ART_quar Σ m HA) MU WM
             (kv_quar Σ W [(c, i)] TZ IZ_A (geo_of_ART Σ m HA) sa_img sa_Tz sa_slot ltac:(cbn; split; [unfold qcacheT; lia | exact I])
                ltac:(apply dsjb_all'; vm_compute; reflexivity)
                ltac:(intros i' Hi' [E|[]]; injection E as E1 E2; subst c; rewrite <- E2, Hn in Hi'; discriminate)
                ltac:(pose proof (ART_wf Σ m HA) as (_ & _ & _ & _ & (_ & _ & HBt & _) & _); exact HBt))).
  - unfold dep_rep. rewrite Dh. exact DR.
  - exact (fs_rep_transport W Σ m m' (ART_fs Σ m HA) MU WM (kv_fs Σ W [] TZ IZ_A (geo_of_ART Σ m HA) sa_img sa_Tz sa_grant sa_shad_app
             ltac:(apply dsjb_all'; vm_compute; reflexivity) ltac:(cbn; split; [lia | exact I]))).
  - exact (ia_rep_transport W Σ m m' (ART_ia Σ m HA) MU WM (kv_ia W IZ_A sa_img ltac:(apply dsjb_all'; vm_compute; reflexivity))).
  - exact (shadow_rep_transport W _ m m' (ART_shadow Σ m HA) MU WM (kv_shadow Σ W [] (geo_of_ART Σ m HA) sa_shad_app)).
  - exact (vis_rep_wmono _ m m' (ART_vis Σ m HA) WM).
Qed.

End SegA.
