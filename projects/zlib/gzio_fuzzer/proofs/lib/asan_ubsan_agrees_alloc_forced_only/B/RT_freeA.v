(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/RT_freeA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 1 of its 300 lines of code is new or changed and 1 line of the source is left out. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_prim_defs R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RT_freeA () := KReplay.lz_vm "#$'XC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B7RT_fkit7fk_slot!t+ugeo0:geo_of_ARTK!t/p8RT_state4ckst02I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!ulq;R_prim_defs2rbC!uhzl_SB!t&z3lay!t%z6p_abeg!wT<3add!tIpA;R_sizeclass9ClassSize!tO=mul!sC<6of_natC!y}19Datatypes6lengthI!{K~00!yg{r_st!t&z2pr!t$z7r_muse!t,{8kUserCapK!xa+7Numbers7BinNums1Z02!sD=8positive!sKI3!#4U=t!tR@1!uxz5l_PR!#3ouiface8SEGTOP_A!t-q6Layout@K_HIGH_SHADOW_hi!wHG!vf{7l_ACEIL!#4#<pow!#5P|7rz!s3$!#;1sglue_defs3ru8!#<n72eq00I!zz?!#5%pA6Shadow4shad!w5=sub!sC=div!tbx3SH!#=K|_T!~b}DNB!t'}S!#@Xr!#FU&6fk_p!#Bar6RT_sep9geo_gran!#7>,!{\/or01I!#>g:4prod00K!sFA1C4!z_&5Lists4List2In!s]=list02!#8Y}A!xu~TCX!{#~TV!t'}FSB!wZB1K!#5q:!#9gz>startup!zb%s!t4z8!t+$_ok!#GZ<moduloI!|3;!#FNq!#>:%?K_LOW!#>9&lo!~ax<live_in!#SAu!w#+6p_ubeg!u6x8rz_fac!y3s;RT_freelift<fl!v<$_room!#7-xabeg_mod8!#9:x8fk_aceil!#85;2!{b<7div_mo!#?l34Znat5Nat2Z9is_nonneg!#8;'9micromega9SatDivModCZ_mod!sP&!sW'!tE;>pow_po!t#'!}184True!#Xe=:pow!sf+!tg4:ZM!s1';!s_%!w6$!#Cn-!#5]70K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#:$3!uO31!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool!#A?>!sF$1!t@A=!t@0C!y[<4f!xF5!{t%5Fals!{u?=mod!|a$bound!}aCdiv!}a1!waI5!#3i73a!ye:!};;2!t<D5Psatz06!sOK2!wf<3nat!sEC!u2O1!#3#?3!sD@2!}%F8!sJF5!sJF3!}FE!v4=6option!u#8!sk2!t6F5!ysI!#\I<Bdiv_le_lower!{G%!wxN3!y[K5!sOK7C!{m78eq_ind_r!#<\<mod_!#f=>8mul_com!#?ox7mod8_of!#I`9x!#I`vfreeA:shad_add8'!v:=add_mod!#AZx<fk_!tS$mono!#<q';setoid_ring<Ring_polynom!zw&!#<p+!sP/:!u0%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK5!sPL4!sPL6!sPL3K!#B}<!ui9!sl0>mk_monpol_list!#]i<opp!sC=eq!#^K<7quotrem!xFE3Mon00!sNFPol!xl:!sN2eq!sLE:norm!xg%!#3?76!#3?$!#6GD7!#k#=N!#YLv!}t$8!|G$rng!#Jd@pos!uT83no!xc=6divid!#uC<:mod_!sJ%!#f99x!#Fg7!#7]74!w$>!x`$1!v~>Z03!#DR;:comparison!#DX=!sL/!wrp3Lib9LiaTuning9zify_done!#>dE6!z3E4".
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
  ltac2:(KReplay.run1z (kr_t_RT_freeA ()) [] "#,USp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000p,2Σg001N!s0$p,1mp,2HAO3S10p,1cp,1ig002op,1nO1p,2Hcp,2HnO7g004MS11g004hS12g005Dg006ag008=S13!sz$O1O1S14p,1cO2S15g009XQ!s7%p,1iO3S16O2S17Q11Q!sm$;6S18Q16g00;SS19!sb$1O2S1:Q18Q!sj$=7S1;Q!sB'g00=Tg00>4g00>Tg00@2g00A!uM+!tJ$<!sk%=O1S1>O2S1?O2O2S1@!tH$1Q12Q1?g00BhQ1<O1S1AO2!s;$Ag00DGS1B!sV%C!tu%EgS1Dg00FES1EQ!s%-g00FjS1F!uq%GO1S1HO1S1IO1S1JO1S1KQ!uL/LO2S1MO2S1NO2!tW$7Q1NQ!vy$GOS1Og00GkS1Pg00HIQ!vw0QO2S1R!vY+IfS1SQ!s<%T!s<+KFS1U!s<&V!u`'8Q1QQ1DQ!u21!s%8g00LlS1W!s:-W!s^G!s%-JO1!s$/S1XO1S1Y!s4'Z!s?,[!sP1!s$9S1\O2S1]g00MQ!v01^O2S1_!u\'QQ14O2S1`!um-8Q14g00O0S1a!ux'!ws&b!s6$!uS%WQ!x&%cO1S1dO1S1eO1S1fO2S1gO2S1h!sS$!u?$iO2Q1]O2S1j!x/'1Q!yo&!tC%5Q1BO2Q1hO2S1k!z,+!s<$S1l!s7'DQ!y=%mg00OMS1n!}/%O2S1o!st-!s=&g00PoS1p!sK'!ym0q!sz-!z>$rQ!sP,S1s!sE%p,1n!s>0t!z7%RMS1ug00RgS1vg00SES1wQ18g00T_S1x!tU$6Q!to/yQ1mO2S1z!s-&{O1S1|!sO$wQ16O1S1}g00U<S1~!s_+Q1rO2S20O2S21O3!uZ-|Q1~!th+!sM&2O2S23!sv$:O1S24!|?&2g00UYS25Q1}O2S26!sn&24!sq$aQ!xH&!z{+W!xd-27O1S28O1S29O1S2!t$$;O2S2<Q25O2S2=O2S2>!sz$OQ!}>$W2!z402?O2S2!x^-2?Q1iO2S2AQ!zP$2B!sd/XM!sd1CO2S2D!sd'SQ!s7%E!su-C!u;3!u'%FO1S2GO1S2HO2S2IO2!t=&J!t=/Yj!t=1KO2S2L!t=-!s7$M!t=-K!t=-WQ!v:%NO1S2OO2S2P!t5+Q!w-'=!s7&!#49%Q1^!sh1!sc$SO1S2TO2S2UO2S2!#49'PQ1!w,$W!st'5Q1|!xH'Q23Q2=!s4+1QQ1zO2S2X!t},1z!#4w0W!xH+YO1S2ZO1S2[O1S2\!}]'2]!sd'}!t9,uQ1vQ!yt&8Q1y!{}/2^O1S2_!z_&L!v|'m!{g/2`!sx$K!s:0apB1000S2b!u7-6O2S2c!s7':!tb&d!v-,!{O%e!s4'!|+$fO2S2gO2S2hO2S2!yt$jO2S2kO2!s$gS2lf0!#9r'Q1@Q1MQ!s:%!s1$11Q1CQ1L!s:&CQ1Lg00[G!yo$Q10!vd&!xp%!#7#$!#9y$`Q1!tv$mO2S2nO2S2o!sR+2o!su&!s1$!s`%2n!s:&!s1$!sn%2m!s:&!s1$!s|'!s:&`Q1jg00\dS2p!#@W0!w4$\g00^CS2qQ1ug00^]S2rQ1vQ1vO2S2sg00_=S2t!s9%!sX%O4S2uQ2uO3g00_]S2vQ2sQ2ug00`4S2w!s4$!sX&g00`T!|o/!zK1!#:n%S2xO1S2yO4S2zQ!sh1!#34%4S2{Q!t&4b1!t&4!{7$|O4S2}!sV5cN!sV1!s~$~!sN5dk!u&=!s%>W!s/32:O1!s$H4S30!uo4C!tG$[O1S3!sH$2!sH4KQ!vS$33g00fHS34Q2sO1S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<!x,$fhS3=!x,%O2O3Q!x:-gB!#5o/3>O3eO6g00hhS3?!sB,!y'&3!{G-u!vd%jHS3@!sE$iO2Q1PO3S3A!{h+g00jhS3B!}~$]g00kBS3CO2Q1VO2S3DQ!sA'Q2|O2Q1TO2S3EO2S3FO2S3GO2S3H!|/+3HQ11Q3AQ3G!s:%!s1%!t;%3F!|C+3F!sN$DQ3E!sN&DQ3Eg00lg!|+1!#HR&p,1n!#IQ,8!uW+Q1yg00nI!#H~,p,1nO4O3S3I!sM$!#?|5!s+$!#?r/3J!#4x$!s@%S3KO2S3LO2S3M!~h%3IQ3!#3s%!s1%!t%%3!#3s&!s1$11Q3JQ3K!sN&JQ3Kg00og!#>`&!u''3@!#?D,mO2S3N!w`&OQ1!#4%%!s1$!so&OQ1og011E!uZ&!v&%f5f6O5!s|$q!uW2!s|$!uV0P!#5#%qQ3P!u%&qQ3Pg012l!w:;2HcO6!u%-6!#@r$3Q!t{$g014K!#6Y02RQ2V!s1-!t7%!s1&!#5O22?Q1ig015jS3RQ1u!{Z%Q2{!{h,{Q3<O3Q!sE,z!sE3;O3Q2q!sE'{!sE3:O3Q!|i&{O2O3O3!sE0!|\%Q!|W0!#5@$!|W$!#Ae%!uv'!#Ah%!wp&S!sH$B!wq$!|2$2AQ!|H%2Q1UQ2?O2O2!sA,!|M%!#@[$?!#:m%3!|\$UO2S3!vI'@Q3V!sy$SQ3U!xl&!s1$!t;%3T!sN&!s1%!vq4CQ31!vM-uQ3!#3V+32!vl5!sE2;!sE0{!sE3:!sE0}!sE39!sE0~!sE38!sE/30!sE37!x8/32!sE36!x8+32!x8'!s$'!sM-!x@8CQ3!#I/%!#FA%!x@+C!x@/!#Cc&!#FL$3!|E$X!#Dd$3Y!xV,3X!xV0C!x9%Z!sD,!xY$2EO2S3[O2S3\O2S3]O2S3^!x+&DQ3^!sw$WQ3]!xT&!s1$11Q3YQ3\!s:&!s1$11Q3ZQ3[!s:&!s1%!xh4KQ2y!xh1!v7-3!xh6!sE1!xh4!sE1!xh4!sE1!xh4!sE1!xh4!sE17!sE02!sE36!y/03!sE35!y/,3!y/3!sO0!y18KQ2y!y1&L!y11K!y1/_!y1-!sY$2S3`!y1&a!y1-`!y10K!y1%b!sD,!y1%MO2S3cO2S3dO2S3eO2S3f!y1&LQ3f!sw$_Q3e!xa&!s1$11Q3aQ3d!s:&!s1$11Q3bQ3c!s:&bQ3cg016DS3gQ18p,1n!#V+&!#K7'3hO1S3iO2S3jQ1rg016eQ1=O1S3k!#;I$Q1>O2S3lg017JS3m!#:I2n!sM'!#Jb+3o!s:'m!ut&PQ3NO2S3p!#J{$!#K%%3qg018;S3rQ1bQ1fO2S3s!#Ok$Q1bO2S3t!so'fO2!s?'gO2!sl1u!sK'!sY$vg018cS3wg019?S3x!t&%f1O3pB0000i202HapB0120S3yQ3vQ3w!si'!t'/!sF$zQ!tl%2TO2S3{Q!ta+2T!ta+2U!ta3|!s|&!tL%2T!tL,!tF'}!tF0!sh0!sF$~!tF';O2S40!tF-;!tF,<!tF241!tF1;!tF442!tF1<!tF243Q3m!#=q'44!v6'6O2S45!s4'!sB$6!xH'QO2S47!tQ'8!s/'9Q34g019cS4:O1g01:OS4;Q!s3'oS4<Q1v!s3$;MS4=!s3+kS4>g01<OS4?!s;'=:S4@g01=YS4AQ4Ag01>9S4Bg01>YS4CQ!sQ&Q4@Q!sG$Q!sB$?=S4DQ1vg01?hS4EQ1v!u4&Fg01@KS4GQ!s<&PO2S4HO4g01A2S4IO7O6S4Jg01AR!t+,BO2S4Kg01B4S4Lf0f2Q3=g01BfS4Mg01CFS4NO2S4OQ1uQ!s9%ff0f2O2Q4NO3dg01DR!t?%f1O3S4PO4S4Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!#4G%1r!#4?$4Rg01E1S4S!wC'Tf0i247__arith!s[$4S4Ui257__sat17!s:$5S4Vi26!s:&8!s:$6i27!s7&9!s7$7i28!s7%20!s7$8i29!s7&1!s7$9i2:!s7&2!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=4cstr!s4$=O!uI'3jQ18Q1;!uR$~!s5$!wv$WO2S4XQ3@!s9,YO2O3g01ENS4Z!s=%Q3kQ3lQ3nQ3qQ3sQ3uQ3yQ3zQ3{Q3|Q3}Q3~Q40Q41Q42Q!{S%!sv+[!{7'jO2S4\Q!{H+4YO2S4]!|y1^g01F5S4_!sg,`Q!s\0W!}T3aQ44Q!{~$!{l$Q!{t&Q!{o&Q!{j&Q!{59Q!{0$Q4Hg01FfS4bQ4FO4Q4IO7Q4KQ4Q!yR%!yF%!y='O!}f,cf0!xv'd!xk%!x]%!xR%!xG%!x<%!x1%!w~%!ws'>!x+&!s[%>i2?!s7&!sf%?!x5%S4e!#<,$4]Q1OQ4Y!tJ$O2g01GMS4f!#f>&4XO!#^^'r!s4$S4g!#<\+4X!s^$!{C&hO2!xFT4[Q4^Q4`Q!w;'p-0!#TO%!#TU%wQ4:g01GhS4ig01HTS4j!#30$I=S4k!s1&fS4lQ!s%'g01JES4mO1O1S4nO1S4oO1S4pO2S4qQ!sf$Q!sa$Q4oO2S4r!s4'mO2S4sO3!zn$JdS4tO2!xu'O3Q!#5m+KPS4!#TX$1KnS4vQ1vf2O2S4wf1Q!s@$!yD'f4!s6;!s[$4O2S4xf3!sE'O4O4S4yO4O4Q!#6j+LLS4z!#6:9M0S4{!sB;TS4|!sB7f6O6S4}!{%@g01N8S4~!wM$NO2S50Q!{4/O7S51g01N[S52Q4AO1Q!ts9!t4CO=S53!v1$!t:$1FO2S54!#8?%3iO2S55O3S56Q4GQ!sP$g01O`S57!s[$F!s^'!#k?%2S58O3S59Q50O3!}1'!tq^!#9q&mO2S5:g01PCS5;!tD'WQ3hO1S5<O2S5=!t=&S5>!t@gD!uH+?Q5;Q54!t,+@!t,,!sn?54!s^$9!wy'8!s$%!#47:i2@4__x1pB012@i2A4__x2!s4$Ai2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__p!s^%D!}z311f4Q1Of3!#3l%S5A!#;_&8f1!xP&B!#9F'f2O2f4O2O3Q12Q1m!|2$5C!s3$!v/%f3O2Q12f4!sW&5O2!#7j0!s+212@!s+$A!s+$B!s+$C!s+$Df0Q4]Q4Y!#GU+4Wp,1nf<f=p+01Cp,3Hn1O!#6k$4!#77R!#7+$!#6y-Q4fQ4gQ4hg01Pj!#;U%!uN&Q4e!#6@d!|C$!#:X2vQ1vf!y_$D!#:]+!zV9!yqL!}4'5?O3!y|$6!y|+!yv;!yn%!xh$!x;,0!#KC%;!v$-O2Q5B!#Fr/@f0!#_%$!wU$2!wUkO5!tY-Q4W!#:b~QVS5EQ4sQ4iQ!#:c&RBS5F!s1&kS5G!sY$rO2Q4sO3S5H!#:L0lQ4pO1S5IO2S5J!sB'q!sE'nO2S5K!#SI%4t!#]a$!#:\2!#:,1!s632Q!#9t0!y=<1!#57_!#8?/W!#5='LQ55O3!#86'!y{-4O3S5M!#7yN!#7%a!#6q%L!#6q'N!{~I4F!s^$M!#6qI!{y%!#6a$!#6Y$!#6Q$!#6I8!#68-2Q3iO2!#65+1!#65'!#6'04!|n&r!sN&4!#6+m!#DT$Wf=f>p+01D!#6+ri2E2H!vN%Eg01STS5O!uu$;Q4W!#ES%v!#Eg'f0!#Ef+i2F1z!vc$Fg01T2!sV%!~;aV!uA_O3Q4Xg01TSQ1rQ4WO2O6O4O4i2G2H!#Ii$Gi2H1H!s1$HQ11Q1t!s+$s!#H@+!$-505P!#HI$5QO2S5RO2S5SeQ5S!sb&5R!#mI%!s1$!sp%5Q!s:&sQ5Qg01U5!#[o-!v=1m!t=3T!#VW&!$$N+5U!#M`+5PO2S5V!#Mc/5W!w,I!#N/fQ4bQ5:!#N&-!#UP$4OQ4PO!zL%!#N67mO2S5X!#N6&!s+$!ztY=ftg01VR!}g'!}a%mQ1;!zY&O!~N%FQ1bQ3=!{0&1b!#AO%O4O5Q!#sr5!wC$Y!#qu&VlS5Z!$5:-fnf0O4!t<'wQ1yO1S5[Q21O3S5\Q5Z!$,K-Q!|P%3@Q18Q3QQ5YO2!|X1f0!ym&]!t{&!}&&P!|z/Q18f0!sc/P!uR+!sU:Q1P!#>&$!sU2!u~&PO2Q5Yf1O6Q3QfoO6!s\$y!sU$g01XN!ui/!~%35TQ!z$Qm!v}3^Q3o!{1-YO2S5_!{11`Q4_!s]3a!s]&2f!sR1bQ4U!y_^?i2I!#Tg%!s[%I!yv%O4O6f2!x[+2_Q18Q5[!$1N$5c!y6$XoQ2^Q1:!v?[_!~U3dQ!~D%2e!uZ1e!vk&5^Q5`Q5aQ5b!{_'!s%$!~,4!#?O$!s+%xf2!#RR+S5ff!#E|&3O2S5g!#?gD!#?EE58Q5LO3S5hQ!#Nn+GO2S5i!#?&3!stF!s+%4Q!#Pm$j!t&$Q5;!s?-i!#@''!#>/T!vY012Q18f1f!xE$k!v2%l!s<%Q!s6%!sF%!#=b0!#=P7f0!$#8'!xG-!{++6p+01AO!ze%!#=HdIi2J!zw&!s[%J!s+$=!#O3$2_Q24!#Ek$2rg01ZRS5m!w<%!s-&O2S5n!yJ%!s-$2w!v,$6!s/'!u-'34!sU%3!#FW$1!#Xv$[<g01[kS5of0f1g01\ZS5p!#H,$]DS5q!sj$FO2Q!s1&!#V1&O3S5rQ!sQ+n!x?$rg01^X!sN$mO2S5sO3Q5sO3S5tg01_BS5uQ!#gg,_^Q!#5M%!#Jl%!#Bx%xg01`OS5vg01`lS5wg01aIS5xf1O:Q4;Q2rQ2r!tH%ajO2g01bR!v'&!uL$c:!t]$wg01c`S5y!t5:Q5vQ5wQ5xQ5of0Q5rO<Q!sSLtO<O4i2K3lm!#iA$K!#i~$O7i2L7fv_lis!#iK$Li2M8hyp!s8,M!#9q&yQ1{O3S5zeQ5zg01dM!s='vQ1!$4P'!$<k$!$BC$!#wH$!$Ls$!$Kh4!$KU$!$KJ$!$2-$q!#AG&!#AS'!#;;%f0O1Q!$Hw1!s;&!|R${Q!$Hb&!$HR$!$G\$!$+Y$!$+=$!$#K$!$F[$!$E}$!#yR$!$EV$!$E$$!$Du$!$DO$!$DD/!t9$!#dZ'5{!$DH'!$D=$!$C]/!sR/!u4$5{Q2_O3Q!$Agj!#<F&!#8MW!#x3%KO2S5|!#t}+1KO!#x$'a!sH,}!#jZ15~!#u0/1K!#u0360!#u0/!sh0!sF$1Q5dQ!#9R6!#\E3!#Sc+!#SX'Q!#f^+r!s/&5K!s/'F!s+$!#Si$!$?<?2x!$>g72!#T5,mO1O2S62O3Q!#gW$O3S6!s'$4Q!#g\0S65!#;H8!s+/vQ1vf6O2S66f6!#;^+f6Q4xO4f2!#TS13!sX&5O2S67O4O4f!#GT'!#<$a!#Qu$!#;r%IO2!#R]&68!#ST`:!s}-E!#da$69O2S6!#I#&S6;!#da`!#hw$ZO2S6<!t;,2YO2S6=!#g,gHQ4bQ6<!srg!#>r$6=!#X0%58g01diS6>!t7$!#f|$bO2S6?g01eLS6@!$]B$3S6AO3S6BO3S6C!#g;/!t^D{!tuV!#XS$8!wj+DQ!#mg98O6S6E!#B0J4H!#iF06F!#Xv&!#XzVi2N4__x5!s4$Ni2O4__x6!s4$O!s+$D!#3B812!#gd%S6G!s3$m!s3%HQ12f5!#Y/$OQ1Pf6!#Y9%8f6Q1;f5Q5}O!#ht%S6I!#8&&!#Yf%!}}$Jf;!sZ&!sd$S6K!#Yh=!#YtHN!s+$O!#Z$'12p,1c!$2I%5<O1S6LO1S6MO2S6N!#Cr6Q!$GV%Q16fFp+01Sp+01mp+029p+02F!$D'$=!w4$!#D:e!s+$Ji2P!#D@%!s[%Pi2Q!s7%3!#Sx$!xX%=Q45g01ejS6OQ16!#:]Y5|Q5~Q60Q!#9>'!$/N&f<O3Q48!#9HD1!#9T=!#8N'!s%'5IO1S6PO1S6QO1S6RO1S6SO2S6T!sZ06QO2S6U!s:1PO2S6V!#:=&JQ64O3S6W!#f?,!#f=<!s+-66!#8_'9O2S6X!#9$-!s=$8O2S6Yf4!s5&:O2S6Z!#9,&!#9~37O2S6[f:!#9~,:Q!#9]$!#9QB6F!#6``FQ5;Q!#8a,\!#6c`i!su$>!vC$?Q6@Q2S!#6B$]!#7jg:!t,$!#8^&S6^!#8ae!#8g'!u,/1e!u,%_O3!#8k&iO2S6`!#Q7-!#;6%FO2S6a!sM'\O2S6bO3S6c!uig6c!t>$i!#<=g!tp%KO2S6d!#=G+3hO2S6e!#:s~7!uA$e!#?u&HO2S6fO3S6g!#@3,cO2S6h!tU'!v4A!#V^$!#}J'E!s%u69O1S6i!#En7!s$FS6jO2S6k!zi+l!#@Ng54Q6e!zB/6CQ6g!$&SL!x':!#?H8<O6S6m!teB8!wP,!#;O$n!ui+o!t_/!tH96F!t,B4!~P$!#3D&S6p!#r?+!#@O^!#@G$!#@?$i2R4__x7!s4$Ri2S4__x8!s4$Si2T4__x9!s4$Ti2U5__x1!#Mq$U!#@x?!s%/2!#e`%S6!$\/$r!#8_$r!$&1$2U!#@G%mf;O2S6s!#SU&8f7Q1gO2!#4&%tQ18f;!#3h%u!#AW'<!s8&vf7!s:&Kf:!#Rx'1;f;f<O2f=!sC$f=Q!zW%w!sf+8f<O!t>';Q1;f9!#BK%Q1;f<f=!#RA$Q11fCQ12f:!xU$!t-,P!t;%2f:!u?$!#u??!#BmlR!s+$S!s+$T!s+$U!#C,,!#DH&!%'v%6x!#Bz9AQ1>!#`:,4Q1^!#C4&@fGf~p+01T!#C8'6p+02>p+02?p+02C!#CB$E!z#$!#CBk!s+$P!s+$!#C+&11Q!$J@%6!w%&eO!#YO'2Q1}Q2=O2S6y!s<+6y!wd$!#[Du5\!s2$2Q5cQ24O2S6zQ1!#[%x5[O2S6{!t>-!u\$|!sN$!#['3!sT%}!s7$!#[&$cQ2_O3S6~Q2kO2S70O2S71O2S72O2S73O2S74O2S75O2!s$[S76f0!w8&6O!#lq\!#Gk=A!#Gkp6SO1S77O!v#$8!#G0+!#YJ$!#G%$!se2!#H#'!#Gt'6VQ64!#G[7!#G]B:Q!#GS/6Yf:Q!#G?76[f4!#G5,3!#G5k!#F`a!#Cz%7O2S79!#::/!tGD!#F'meQ6_O3Q!#Ee&!#EAn79!srhd!#Wm/!#E'|58Q6fO3S7!#J9$!#Dm'!#BNdj!#BC+!w<+!tB&LQ6AO3O3S7;Q7:!#B\b!#BACL!uQ$!#B6&!#B3D!{#A!#[O$j!#H6G!u{%!{I+!#BZt!#BR$!#BJ$!#BB$!#B9P6qQ!#A}$5!#A}$!#As-8!#As+Q!#Af&6vf8!#A\'!}{$<!#9:&;!#A@$f=O2Q!#AU/9!#AU'<Q1;f:!#AU,9!#AU3;!#AU2Q18f:f;O2S7!#Ba$Q7=!#A`~!#A`N!#AOA!#AF+!#AY'6fEfL!$9/$+01Yp+022p+02;!#AH$+02Dp+02H!#AR~!#AR1!w+&!#E\$Q1:!#AZ0!#?2$24O2S7>Q2>!s<%!s1$Q76f0!s1%g01gJS7?!$-mM!#qy/!#=m,!#=U1DO3S7@!#=X1Q!$'25!$I^D!}`A:Q!#f^/7A!#3+'6F!$IVJmf0O2S7!%,a$Pf1O2S7C!z-/f0!$?/++01\!$IMk!xP/=!w@`!w35!$_|0S7D!tpeO4Q2fQ7?!$1/-!yFiEO3S7E!yF~!yF&!$Fs%!yF,F!yFVr!yF%GQ!y<5!v6&fP!y9~!y9\!v~$!xvkeQ2`!#:+$g01gkS7HQ5]O1S7I!#KS+3@f2f1O2!$>P&hDS7Jf2f3!#8S&S7KQ7J!$3F$!sZ,3!s5%PO3S7L!sO%Q7LQ7Jf3f4!sa'g01hdf2f1f0O3f1n20010!s#$12!s-%0!$wF&V1b!x/$Vi2W1!$wP$W!#<7%7IQ7!#p@+12V!s+$W!~O-!$ED2!{I\H!#L@3!$DvD>!#5hW4GQ4H!#@J&6S7M!$l><!w9$1m!w3&NQ!$rP'7O!$E=e!yQ6p+01IO4Q7J!%Is0g01iH!#@o&!td%!wG+;f0Q1mO2O3S7P!x,$FQ2af0!x/$P!wd&!w^\L!w^51!#P`05E!$XU'ibS7Q!s1%jK!s-&l!$Ul&7RQ5K!$'/%!s[+Q5JQ4rO3!#Pg,!$Y'%7S!$XJ%!#q5I!s+%5g!$kK-!s2/S7T!sA0!$Y$23!s65wO4!#PmF!z/Db!#6Q-U!#OyC!$'ia4Q4G!#KZ&=Q5!#KPL!#>\,!#O,F!uI,VO8S7W!#InR!y^,1O!#?L%!#96%3O2S7X!$L4%2Q1;f3!{H&!#?w%!sG$Y!#I#%4!$XUN!#9|->!$N9+CfW!$gO$dO!}v%!~6k=i2X2Hq!uh$Xi2Y1!s1%Yf1f0O2i2Z1x!#7B/112Z000i2[2R!v^%[!s+$Ei2\2Hr!sc$\Q2bQ4f!#`Y&2!#oSKW!%]2,!s5$2!%d<GO1S7Z!%f^$7[!tAR!tJ5!s%JY!tdE!s$AS7\!u&&!#aG$!#cl4!#O#$4Q1;p,1c!#O#%S7^!%0N$7!%9,':Q18Q7^Q!%l?%7!%fk,7^Q6jO!%eN%7a!s?'?!#jn$7!%Z3$!#dd?!#dYF12Q7Z!%`D$7cQ!#dd1!sC&KO2S7dQ!#do7!#L{$7^O2S7eQ75O2S7fO2S7gO2S7!u1$iO2S7!u&$kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81!$kk1!#:AM!#dG<IO3S82!#GP~!#GP%H!#7}083!#6:'83!#5\BS84!#5M&!$YB%O!#Mp&85!#4h-S86f0Q1Qp+02G!#GZw!#S?04fQ7[Q81!w^l!wQ~!wQ,EQ1vQ7ZO2S87!#:808!#<9+88!#L-I7Zf!z]$9!s3&1!$tn2!wV&?!wV~!wV/]Q80!wV~3g!$^J18:Q7HQ4RO1S8;!#EC3!%8;&20O2Q5Y!$d9$1000S8<Q4Z!#Xy0=g01kJg01l!vp$=Q4ceS8>O3S8?Q11Q5_Q1OQ5!%3}&S8@Q5ug01lVS8A!te3BeS8CQ8B!u$$!$]p/8DQ!tx,p!tx42O2Q5P!tx/E!tx$!#TS,!tb%F!tb$V!tb$P!tb+GQ5uQ8A!tB3HeS8IQ8H!t]$!%B_%8J!tW-6Q!%;`-!sI&O2Q3Q!tY/K!tY$6!tS,LQ11Q47Q1OQ3Q!tS+M!tS'!t8'NeS8OQ8N!x-1mO2S8PQ7HQ7NO1!x':mQ!%uv/!sZ$QO2Q3N!tg/R!x<1mQ8=Q5XeO3S8SQ11Q3p!tq$N!#Bw$2S8T!tq'!t$1UeS8VQ8U!~WXg01n:S8W!#G+U!$/?'bO3S8XQ!$28S!#?p'!#@KB6L!#?sD!s$7S8Y!$NV'!#58G\O2!#551Z!#IKD!#:7-ZO!#5[G!%g\%8f0!$+s$8[Q8Y!#ht%\f0!{+$85!s5&!#i$4!#5{-6p+02SO!%E+$4Q7]ei2]3H1!tB%]i2^3H1!tU%^i2_3H1!#S]$_i2`2H!#6;$`i2a2H!#6M$ai2b2H!#6_$bi2c2H!#6q$ci2d2H!#7'$di2e2H!#7=$ei2f2H!tM%fi2g2H!tH%g!s+$Ei2h!$FA%!sI%hi2i!s7&!sf%ii2j!s7&!t'%ji2k!s7&!tH%ki2l!s7&!te%li2m!s7&!u&%mi2n!s7&!uG%ni2o!s7%4!ud%oi2p!s7&!v&%pi2q!s7&!t~%qi2r!s7&!tx%ri2s!s7&!tx%si2t!s7&!tx%ti2u!s7&!tx%u!s+$=Q4fQ1_Q7~!#={~vQ!$mO<w!$X3-S8\!#>;_!~8%!$R8+8]!{U,]!#QDH!t|&12Q8[!#_u$!$k\$!{c&^f!$kb7f0Q1^!{L&C!{G'!s+$!#>I{1`Q7}!w|~!w|9!wgb!%?a%!wg,_!wg,_!wgIS8`!wj+f0!wi&!#dD$!w^5S8af0Q14!wa&;!wa~!wa/jQ7|!wa0!w[/!wm%!wa~!waZ!$uf06_O3S8bQ!$KU058Q6b!#\1'S8c!x,,c!|nS!#{v$0!#|p,8^!|~'!}%&!s@+18f2!}8$!}3;QQ14p+02:!xP~!xP-7_Q7{!}3B!x8/!#e5@!xP;!#64@5gO4S8d!xcg4Q6BO3S8e!xX$!%:|'8f!xM,f!#`[Y!#>y&;f1!$_G&2!#6T-;f2!s>'3O2!#`7>6!$#N$!xU$T!%1p%!xU~!xU$`Q7z!xU~!xU+!x[?!%%}$!s1$67!%Uk0!xja!$4+35L!#gP&iQ6AO3S8gO3!$5[+79O3!~Z-h!y3,h!$1XZ!ux3!yE&!#XK$i!~g&!#fr%!$/y+!%%Y%!y]%5k!sM&3Q1;f4!#`G&8j!yr$!%Om$O!%&,A!s+$Nf0Q1>!y{&!$-N-p+02PO!yu%!z/~!z/$aQ7y!#90A!z/^!%KK7Q!%KF0Q4s!#qP%!%JJAw!$bF2!#p9%4!$u5$4!#q:+!$BD,!ztd!$ty/WQ2YO1S8kO2S8l!zX+m!#pA`!$u+,28O2S8!$Vm'8o!t$D!$;u9}Q!$WQ0!#7;D8eQ6k!#<j$8b!tO&!$;S]!$;/37XQ7YQ11f6Q12f3!$9J'2Q18Q8j!#i@%!|e$gO!$9@:!|\=!$8J:!|n&fTp+01a!$7j$!|K%!|i~!|i$bQ7x!#GV~!#4x0!$LO15KQ7S!$lnC!|a35gf5Q67O4f5!s>'xf5!#MF-p!|_G!{wE!{?]!{/@!#90$!%;c%8qQ!$Ge=!#O=?!s`%k!{le!#9g7rf4O2S8rQ5C!#p-&;!$0G$!%S,%f4!{t$!|+&;!$0$$!s9$!{{RN!#yg,!#^Y,!$[j/!|$'+02L!|$~!|$-1oQ7w!#lS~!#lSV!$#e,7A!#]>F!$?9%m!#ki6!$?6,a!#ko~!#ko+1qQ7v!#3t~!#3t&!#Ol3d!#DCf!#Iy+s!#Cl+s!#Iy[8if2O2Q5l!#IV>!%Ef;p+01S!#Ig~!#Ig+1sQ7u!{q~!{qY!$An+7!$AnG7!%-w$r!{q7!$-m&T!{n~!{n/tQ7t!vo~8`Q!#[%$p!#?E'nfX!#U[~!#U[+5\Q7s!#?8~!#?8?7Q!s+$R!$;7%sO3S8t!%?M28u!$;&C67!#?8-!s20!%?H25Q4x!$dv%!#V{$v!#aCb4GQ5!#>O&S8w!#?kB!$:kD!%>n,8w!#>gou!%^C$5kO3Q6GQ6H!s9&3Q18f4f5O2S8x!#v0&!#>Pa20!$n-$fQ!#>L%!#>G~!#>G+6zQ7r!{7~!{72!%Hw78tO3S8y!{/4z!{/G!%GL,S8{!%G[/2!#Qb76Q66O4S8|!%G{%!{B+!#QZ`!%FP&8kO1O2S8}!#<C/!#QT_8}!|C$j!srJ!|@Qs!$eFf!xU612f5!$Q,+f6!|T%!#:B$6O2S8~!#CB%6O2S90Q12Q8xf6!$BiN!|b/!s+$Of0Q2_!|k74Q22Q5[fOfP!|m'!|C%!|m~Q4fQ26Q7q!#;R~!#;R&}Q25fI!#;K~!#;K+2>Q7p!#t5~!#t5}!$q%$!%>H-!#3s$91Q58!#cp+92!|0+92!#oLQf0Q18Q2<f1O2S9!&3i%1!s:&2O2S94!#o9925Q24f!#yC~!#yC,2@Q7o!zY~84Q86f0Q2?p+01H!#ER~!#ER+2BQ7n!zY~!zYy!#qH'!#vw&!#{s'95!zF,5!#vlTf0Q1iO2!$$c0i!#qF$!z@81^!wv&@!zC~!zC/DQ7m!zC~!zC+Cfz!z@~!z@-7cQ7l!uH~8:Q8<Q8?Q8@Q!$@]$8DQ8EQ8FQ8GQ!$?8$8JQ8KQ8LQ8MQ!$={$8PQ8RQ8SQ8TQ!$<<'!#yb<!#Aa%!s63!#B/'w!%w[-!#bmG!$<p^!&I7%!%qU$96!$<x+2|O2S97!#AN&88!$:lO!#CmWHQ4bQ!#m4'!#A}+8O8S9!#A~K!wD'!$;n+31O2S99!&gI$89!$;g%OQ1P!&E{%Q7Z!#{t/!#AN7!$%M$2Cfyp+01G!$<&$!{Q%4Q7ce!s0$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$!$u8$!s\%!&]A$!$;=%!s+$!&\U$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!%sV$q!s+$!&[M$s!s+$!%sC$!$9S,2JQ7k!|Ql!&e-%HO2!&e',HO!&e''I!vs1!&e$0H!%nv2!&d}0!sb/!sC$!$VD&KO3S9:!#94~!#94'!{w%!%5&5!#9iH!#AA-G!%;r%!sv/!#9kR99!#9d/2I!#9dACft!#9a~i2v!$Aq%!u2%vi2w!s7&!u=%w!s+$!z6%LQ7j!#:'~!#:'&Kfi!#:'~!#:',dQ7i!#:'~!#:'o!#:-<!#9|/3Q7T!$q5>w!$/W0!#:;~!#:;'2y!#:;$;Q5;Q!#:0~!#:09!#V}%d!$Ov+!#De'8!$pe\!#:>,2yO2S9<!#:>64O2S9=Q9=!#:D%!$p]R2CQ1QQ2Kfhfu!#:U,!{o%4Q7d!#:U~!#:UnQQ7h!#:UrO!#:U/O!#:U+P!#:U>O!#:U@P!#:U1!#:H~!#:H-;!#:HkN!#:Hf<!#:H0P!#:HAKfc!#M'~!s+$v!s+$!#:2-RQ7g!#R/~!#R/|91Q54!#R/3!&YC+9>!$IuU2<f0!#R/+93!wx@5p+01M!#R$~!#R$,VQ7f!woB!wc/!w{/!#y={6p!w4+6p!#y=F12f0!%fx&f1!',~2@!vv$p+01L!#@N~!#@N,eQ75!vsB!v[/!{p<!vs9!%O/5!#n\'6!$6w2S9?!#?}?!#R{&5g!#vO-!%|I4!#vW'!$7K%!$76~!$761!}j?6aQ5!&2cN!#no?7Q5;Q6a!srK!%W#9!&3&;7O6!#95J!%VV$8!%y=&O!%Uuf!%UW6!$8Y%2f4!$Qb&7Zf5O!%Sw'!&22%5O2!%Tg$!%T2&5Q1;f6!$KH%!#Ao?!#Au7!s+$!#oi-Df0Q!&1k9!$A}1!%R}&?!$B/$!}V%!#yd~4fQ6{Q74!#yd~!#ydB5JQ8y!$B23S9@!~9H!#y9+8{O4S9A!~<<6!$%d$9Bf6!s@4!s6%66!$LR2!~cE!#J>Y5;Q!$LX'!#K2b5;!'3M,!}8N50!}8-S9C!tV`!#r&$!$N,%9O2S9D!uUg58!&s7+9D!''|l!%R2$!&Dig!$Pw$!x<58_!vv%E!#}byQ1P!#ti$F!&cb'f7!#KH112f1!#5I$u!$/K'6f7O2S9GO3Q8~Q9!sK$5!#~1$H!#5BcOf0!$/]%!#5E45[Q25f1fI!$/v+!#58~!#58+|Q73!#58~!#5831vQ!#4m:!s+-67f7!$/A,!s2/!$/M87Q6[!sO%x!#@T6!sR36!s{2!$bRl!$/p%!#Jq'LO3S9I!}Oh!$[X'ZO1O2S9J!|k$}!t&g9J!$1&|!#3$@jQ5;Q!v?+O!%ovmQ!z;812f6Q9!$RT%!~N$!~_&7Q18!$Rr$!$1o'!&2%&m!s0+8!~m%!#OA%7!#A:g!%mx%f0Q24!$2-95!$2-%C!$20-!~I%!#P6~4fQ2XQ72!#3#|!%tJ8!&\%?67!#?p-S9K!#x'-!~V+8|!~2Q!$e$g!$Pc+9L!suC!sHE!#?:E6f!#=<g!$3+$fQ8gO3S9MQ5!&#[~1!&YU'!&Gu'!&Y7L!um$g01n^S9N!s7$h!%ZP-!#3E+!#3Ge!%|#96GQ7Y!#MT%3!~w-8Q1;f7!$qS&9O!#Me58O2!&Xn%f6Q1xQ18f7!%|8$mO2S9P!#3SE!#3YN!#Ms3!&XT%!#Mz'6Q1!#?U%W!#M{0T!&X`w!s+$!#3h4]Q71!#3h~!#3h6!s%+!&6d2UQ6WO!&W'G!#4#$!#4A$[f9!#Y:=66f9!&6p$!#rS&6Y!sW1O4S9Q!#4Q~!#hh+8!|>$Q!$hv/!#5Pe8!#47l!#4='!&6\/!$}V'6bO3S9R!#6h'S!#4Pw!&S2$hQ6aO3S9TQ5;!$/m,!#D/@nQ!$l9/!v1h4Q6h!u~/9MQ9T!&Q#y;O6!tbB!&\N$!&5a+S9U!#7eI!u3%!#7`$j!zH%!#z0%\!'Ba$;Q!xI+!#7s-!#D>f!s+$!&56-!&50C2Q1rf8O2S9V!#83%!#7Q$f6O2Q!%jn$!&Ov$5!%6x%!$pk+9f:!#8;+;!$pk-8f5!&Nk$8Q18f9Q1;f8!%+$,:f;!%+$&1f?Q12f9!$zW09P!vK$!sc&\O!&4qR!#EeI!s+$!&4_-!${53!&Nv2!#9S$Q!#9V-!#9S$R!#9S':p+02Lp+02P!#9X$A!x3$!#RC~4fQ6}Q70!#RC~!#RC0!$Zg4!%+v:5Q5g!${@-!s=+9K!#_HH!#]/b!#\0,54!#\07!#ZA$!$b?h!#Z+$!&rq0!%tc+8!#Z,$!$bZ+2!$bR$!{1Y!#Yb%!#Y_61}f1!#Y]+!yt%!z@~!z@$~Q2k!z@~!z@3!$j2+!$i7bL!#Un~!#Un@4G!#Mg+!#8R^!v<3!z0'8i!$i^0Q18!%%-$f5!$i[j_!#Tf%P!$i[~!$i[31LQ2j!z+~!$x1XV!xg+7V!#}rHQ1K!&$s'K!$x86!#9r%p+02K!#}x~!#}x+2bQ2iQ2`!$5Nl!$Gi&J!&2V4!$?Us!s%+!&3O0Q!&|{-4q!$3p$!&36'!'dz06RO2S9W!$wH26UO3S9X!s=35!uL$rO!+9V&!%A~$!t&+!se,TO3!s:&9X!sW&!#u\,!tQ'!':%/mO2Q!'9?$!sr178!s:+!u%%77O2!t''W!tB-VO!+;A-!&5R&O2!&5VJ!#ux14xf2Q66O4!'9v$!#]$39Bf6Q9A!#v7]7M!#XsK!'g015:!#gd%6i!#<P$<!'N0-!#?%B!s=:J!t\[4FQ50O3!#uh&GO2S9Y!t_N!&7yD!t_@9Y!&?y/!srC!#S}a6<!t<9!&7f&!#LLdQ!~>57O!#;+%!%ts+f6!$>-$!#:y&Q4T!#BZ,!'iZ%6O!%Ou$!sJ'!&8w$!$u,-1PO3S9ZQ8~Q9ZQ90Q7<!#C#=!#KDUf0Q8QQ20Q5Y!#<@+3N!#<C'f3f<fLf_fap+01ep+01n!#]?&Q2aei2x3H1!$;J$x!s+$!$Gpd!#9Ew!$F-$Q4fQ2cQ2h!#^@~!#^@6!$8,4w!#j[0!#KJ$!$7O~!$7OG!#i_%!'/?K!sr?7;!#iQf5N!#i#0!$$[$O!#hC~!#M%+!}V$Q!'As$6Jf:O2Q!$$%f!s+$!$6K<!'A5&!#gV'!#gQ3!#t;~!#t;+dQ2g!#gQ~!#gQH6W!#gF:!#fCf!|>E!#cy~58Q6hO3S9[Q!$@b/!#;&@a!#cyoj!#cn0[!#cnK!#beKj!#bG;!#bE~!#bE9!#b;%m!&oz'8Q!'MH$!%r:-4!#b@34f8!$B<'f9!#b@,8xQ18Q9OQ1;f5f9!#b++>Q12f8!#b+,9G!#tg%!#a|N!#avk!%U31!#av+!&oN,T!#aq<@!w_$!#3x~4fQ2eQ2f!#SQ~!#SQV6!&gLNS9\!}Y$q!&gE1S9]f0Q22fA!#S@~!#S@%!v_}9\Q!u?%0fB!u?~!u?&!$F8&!s$kQ76ei2y3R!$qT%y!s+$G!s+$Hi2z2Q!'Z;$zi2{2_H!s2${!&Wq$!&Wl'10121!&h0&212!sL&i2|2Q!+DV$|!sXCi2}3HAB!s3$}Q1{f0!%r&%Hi2~2Q!#Gs$~i302Q!tv$30i312Q!z+$31i322R!v{$32i332U!z8$33i342U2!s2$4!tP?012Hi352U1!sR$5!sR=i361U!t7$6i373GS!v<$37i383_H!sq$38!se'11!t9;93GS!tr%9!t:+!sS:!w82!sy<:3GS!u5%:!sS?!vq$3;3GD!u0%;!u%1!t-=<3GD!u%%<!u%k=3GD!u%%=!u%C!tt%i3>3GT!tT%>!tTk?3GT!tT%?!vWE@2X!yf%@i3A2X!s^%A!{DD3B2M!z^%Bi3C2R!{|$3Ci3D2R!uE%D!sjEE2R!tJ%E!u1$[!sXEF2F!zQ%Fi3G1F!s1$G!{oEH3R16!sS$H!sSC!w'2!tX<I3_H!u3%Ii3J3PG!ux%J!s`'!|9=K3_H!w,%K!sSC!sL$8!y-e!u%%L2P!ts%Li3M2P!wm%M!yfEN2P!u`%N!sREO2P!uR%O!v#EP2P!x;%P!u2EQ2S!u2%Qi3R2!#3q%R!xhES2S!u2%S!sRET2!#3v%T!t^Co").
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
