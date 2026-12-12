(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/openssl/bndiv/proofs/lib/A/RT_freeA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Mem Frame Cells Step Arr ImageA Exec RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit R_sizeclass R_cache_defs R_prim_defs
  R_thread R_m2s R_leaves R_poison R_setshadow R_glue_defs R_sec_defs R_depot_defs R_fs_defs R_tlsgetaddr R_intalloc
  RT_state RT_rep RT_frame RT_trans RT_facts0 RT_sep RT_malstate RT_freelift RT_geo0 RT_fkit RT_freestate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_freeA () := KReplay.lz_vm "##{XC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A7RT_fkit7fk_slot!stegeo0:geo_of_ARTK!sw`8RT_state4ckst02I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!uLa;R_prim_defs2rbC!uHjl_SB!srj3lay!sqj6p_abeg!vl<3add!vmdsizeclass9ClassSize!t?=mul!sC<6of_natC!y,19Datatypes6lengthI!zCo0!xokr_st!srj2pr!spj7r_muse!suk8kUserCapK!wi+7Numbers7BinNums1Z02!sD=8positive!sKI3!~e>t!tR@1!uhj5l_PR!~7fiface8SEGTOP_A!sva6Layout@K_HIGH_SHADOW_hi!vpG!v6k7l_ACEIL!~G=pow!#3`l7rz!s3$!sxdglue_defs3ru8!#9v72eq00I!yr?!#39a6Shadow4shad!v]=sub!sC=div!tRh3SH!#:Sl_T!}&mDNB!ssmS!#=0b!#B5&6fk_p!#>qb6RT_sep9geo_gran!#4v,!zD/or01I!#;O:4prod00K!sFA1C4!yW&5Lists4List2In!s]=list02!#69mA!x5nTCX!ywnTV!ssmFSB!vrB1K!#3q:!#77j>startup!yj%s!s|j8!st$_ok!#C:<moduloI!{';!#6'b!#;2$?K_LOW!#;1&lo!}9h<live_in!#MAe!vO+6p_ubeg!tnh8rz_fac!x;c;RT_freelift<fl!ud$_room!#4vhabeg_mod8!#6bh8fk_aceil!#5m;2!zJ<7div_mo!#<D34Znat5Nat2Z9is_nonn!#M&=>pow_po!sN'!{@84True!#Q\=:pow!t6'!#7'&9micromega9SatDivModCZ_mod!sP&!t?+!sW4:ZM!s1';!t8%!v~$!#@6-!#3}70K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#8H3!uO31!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool!#>w>!sF$1!t@A=!t@0C!y[<4f!xF5!|M%5Fals!|N?=mod!}:$bound!|QCdiv!|Q1!waI5!#3i73a!ye:!};;2!t<D5Psatz06!sOK2!wf<3nat!sEC!u2O1!#3#?3!sD@2!}%F8!sJF5!sJF3!}FE!v4=6option!u#8!sk2!t6F5!ysI!#Wa<Bdiv_le_lower!{G%!wxN3!y[K5!sOK7C!{m78eq_ind_r!#<\<mod_!#`]>8mul_com!#?Oh7mod8_of!#Gp9x!#GpffreeA:shad_add8'!ur=add_mod!#A&h<fk_!tC$mono!#<A';setoid_ring<Ring_polynom!zG&!#<@+!sP/:!tx%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK5!sPL4!sPL6!sPL3K!#B~<!ui9!sl0>mk_monpol_list!#Yi<opp!sC=eq!#ZK<7quotrem!xFE3Mon00!sNFPol!xl:!sN2eq!sLE:norm!xg%!~g86!~g%!#5oD7!#eg=N!#VTf!}T$8!|7$rng!#I|@pos!uD83no!xS=6divid!#n{<:mod_!sJ%!#aq9x!#F#7!#6u74!vp>!xP$1!vn>Z03!#Cj;:comparison!#Cp=!sL/!wb`3Lib9LiaTuning9zify_done!#=lE6!ykE4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ListNotations.
Open Scope Z_scope.

Definition W_A1 (T DNB SSB M n usp : Z) : list ivl :=
  [(T + 2824, T + 2840); (0x1a1348, 0x5b1370); (DNB, DNB + 2 ^ 20); (SSB, SSB + 2 ^ 23); (M, M + 24);
   (shad (M + 16), shad (M + 16) + ru8 n / 8); (usp - 2400, usp - 2128)].
Definition IZ_A : list ivl := [(0x1a1348, 0x5b1370)].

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
  ltac2:(KReplay.run1z (kr_t_RT_freeA ()) [] "#,UYp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000p,2Σg001>!s0$p,1mp,2HAO3S10p,1cp,1ig002Op,1nO1p,2Hcp,2HnO7g003]S11g0048S12g004Tg005ag006mS13!sz$O1O1S14p,1cO2S15g0088Q!s7%p,1iO3S16O2S17Q11Q!sm$9FS18Q16g009cS19!sb$1O2S1:Q18Q!sj$;7S1;Q!sB'g00;Tg00<4g00<Tg00=bg00>n!uM'!tJ$<!sk%=O1S1>O2S1?O2O2S1@!tH$1Q12Q1?g00@8Q1<O1S1AO2!s;$Ag00AGS1B!sV%C!tu%BWS1Dg00C5S1EQ!s%-g00CZS1F!uq%GO1S1HO1S1IO1S1JO1S1KQ!uL/LO2S1MO2S1NO2!tW$7Q1NQ!vy$D?S1Og00D[S1Pg00E9Q!vw0QO2S1R!vY+FFS1SQ!s<%T!s<+GVS1U!s<&V!u`'8Q1QQ1DQ!u21!s%8g00HlS1W!s:-W!s^G!s%-JO1!s$/S1XO1S1Y!s4'Z!s?,[!sP1!s$9S1\O2S1]g00IQ!v01^O2S1_!u\'QQ14O2S1`!um-8Q14g00J`S1a!ux'!ws&b!s6$!uS%WQ!x&%cO1S1dO1S1eO1S1fO2S1gO2S1h!sS$!u?$iO2Q1]O2S1j!x/'1Q!yo&!tC%5Q1BO2Q1hO2S1k!z,+!s<$S1l!s7'DQ!y=%mg00K=S1n!}/%O2S1o!st-!s=&g00LOS1p!sK'!ym0q!sz-!z>$rQ!sP,S1s!sE%p,1n!s>0t!z7%M]S1ug00N7S1vg00NUS1wQ18g00O_S1x!tU$6Q!to/yQ1mO2S1z!s-&{O1S1|!sO$wQ16O1S1}g00P<S1~!s_+Q1rO2S20O2S21O3!uZ-|Q1~!th+!sM&2O2S23!sv$:O1S24!|?&2g00PYS25Q1}O2S26!sn&24!sq$aQ!xH&!z{+W!xd-27O1S28O1S29O1S2!t$$;O2S2<Q25O2S2=O2S2>!sz$OQ!}>$Qb!z402?O2S2!x^-2?Q1iO2S2AQ!zP$2B!sd/Rm!sd1CO2S2D!sd'SQ!s7%E!su-C!u;3!u'%FO1S2GO1S2HO2S2IO2!t=&J!t=/T:!t=1KO2S2L!t=-!s7$M!t=-K!t=-WQ!v:%NO1S2OO2S2P!t5+Q!w-'=!s7&!#49%Q1^!sh1!sc$SO1S2TO2S2UO2S2!#49'PQ1!w,$W!st'5Q1|!xH'Q23Q2=!s4+1QQ1zO2S2X!t},1z!#4w0W!xH+YO1S2ZO1S2[O1S2\!}]'2]!sd'}!t9,uQ1vQ!yt&8Q1y!{}/2^O1S2_!z_&L!v|'m!{g/2`!sx$K!s:0apB1000S2b!u7-6O2S2c!s7':!tb&d!v-,!{O%e!s4'!|+$fO2S2gO2S2hO2S2!yt$jO2S2kO2!s$gS2lf0!#9r'Q1@Q1MQ!s:%!s1$11Q1CQ1L!s:&CQ1Lg00UG!yo$Q10!vd&!xp%!#7#$!#9y$`Q1!tv$mO2S2nO2S2o!sR+2o!su&!s1$!s`%2n!s:&!s1$!sn%2m!s:&!s1$!s|'!s:&`Q1jg00VTS2p!#@W0!w4$\g00WcS2qQ1ug00X=S2rQ1vQ1vO2S2sg00X]S2t!s9%!sX%O4S2uQ2uO3g00Y=S2vQ2sQ2ug00YTS2w!s4$!sX&g00Z4!|o/!zK1!#:n%S2xO1S2yO4S2zQ!sh1!#34%4S2{Q!t&4[A!t&4!{7$|O4S2}!sV5\N!sV1!s~$~!sN5][!u&=!s%>W!s/32:O1!s$H4S30!uo4C!tG$[O1S3!sH$2!sH4KQ!vS$33g00^hS34Q2sO1S35O3S36O3S37O3S38O3S39O3S3:O3S3;O3S3<!x,$_HS3=!x,%O2O3Q!x:-_!#7l03>O3eO6g00a8S3?!sB,!y'&3!{G-u!vd%bHS3@!sE$iO2Q1PO3S3A!{h+g00bhS3B!}~$]g00cBS3CO2Q1VO2S3DQ!sA'Q2|O2Q1TO2S3EO2S3FO2S3GO2S3H!|/+3HQ11Q3AQ3G!s:%!s1%!t;%3F!|C+3F!sN$DQ3E!sN&DQ3Eg00dW!|+1!#HR&p,1n!#IQ,8!uW+Q1yg00ei!#H~,p,1nO4O3S3I!sM$!#?|5!s+$!#?r/3J!#4x$!s@%S3KO2S3LO2S3M!~h%3IQ3!#3s%!s1%!t%%3!#3s&!s1$11Q3JQ3K!sN&JQ3Kg00g7!#>`&!u''3@!#?D,mO2S3N!w`&OQ1!#4%%!s1$!so&OQ1og00hE!uZ&!v&%f5f6O5!s|$q!uW2!s|$!uV0P!#5#%qQ3P!u%&qQ3Pg00i\!w:;2HcO6!u%-6!#@r$3Q!t{$g00jk!#6Y02RQ2V!s1-!t7%!s1&!#5O22?Q1ig00l:S3RQ1u!{Z%Q2{!{h,{Q3<O3Q!sE,z!sE3;O3Q2q!sE'{!sE3:O3Q!|i&{O2O3O3!sE0!|\%Q!|W0!#5@$!|W$!#Ae%!uv'!#Ah%!wp&S!sH$B!wq$!|2$2AQ!|H%2Q1UQ2?O2O2!sA,!|M%!#@[$?!#:m%3!|\$UO2S3!vI'@Q3V!sy$SQ3U!xl&!s1$!t;%3T!sN&!s1%!vq4CQ31!vM-uQ3!#3V+32!vl5!sE2;!sE0{!sE3:!sE0}!sE39!sE0~!sE38!sE/30!sE37!x8/32!sE36!x8+32!x8'!s$'!sM-!x@8CQ3!#I/%!#FA%!x@+C!x@/!#Cc&!#FL$3!|E$X!#Dd$3Y!xV,3X!xV0C!x9%Z!sD,!xY$2EO2S3[O2S3\O2S3]O2S3^!x+&DQ3^!sw$WQ3]!xT&!s1$11Q3YQ3\!s:&!s1$11Q3ZQ3[!s:&!s1%!xh4KQ2y!xh1!v7-3!xh6!sE1!xh4!sE1!xh4!sE1!xh4!sE1!xh4!sE17!sE02!sE36!y/03!sE35!y/,3!y/3!sO0!y18KQ2y!y1&L!y11K!y1/_!y1-!sY$2S3`!y1&a!y1-`!y10K!y1%b!sD,!y1%MO2S3cO2S3dO2S3eO2S3f!y1&LQ3f!sw$_Q3e!xa&!s1$11Q3aQ3d!s:&!s1$11Q3bQ3c!s:&bQ3cg00lTS3gQ18p,1n!#V+&!#K7'3hO1S3iO2S3jQ1rg00m5Q1=O1S3k!#;I$Q1>O2S3lg00mZS3mQ1bQ1fO2S3n!#Nn$Q1bO2S3o!sU'fO2!s?'gO2!#Jl$!#Jr%3p!sK'!sY$qg00nBS3rg00n^S3s!t&%f1O3pB0000i202HapB0120S3tQ3qQ3r!si'!t'/!sF$uQ!tl%2TO2S3vQ!ta+2T!ta+2U!ta3w!s|&!tL%2T!tL,!tF'x!tF0!sh0!sF$y!tF';O2S3z!tF-;!tF,<!tF3{!tF1;!tF5|!tF1<!tF3}g00oBS3~!#>|140!vA'!#O=+4!#Qo'm!zO&PQ3NO2S4!te143Q3~!#=q'44!s\'6O2S45!s4'!sB$6!sm'QO2S47!sg'8!s/'9Q34g0103S4:O1g010_S4;Q!s3&1?S4<Q1v!s3%]S4=!s3'2;S4>g012_S4?!s;'3JS4@g013iS4AQ4Ag014IS4Bg014iS4CQ!sQ&Q4@Q!sG$Q!sB$5MS4DQ1vg0168S4EQ1v!u4&Fg016[S4GQ!s<&PO2S4HO4g017BS4IO7O6S4Jg017b!t+,BO2S4Kg018DS4Lf0f2Q3=g0196S4Mg019VS4!vu$OQ1uQ!s9$:6f0f2O2Q4NO3dg01:b!t?%f1O3S4PO4S4Qi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3!#4G%1r!#4?$4Rg01;AS4S!wC'Tf0i247__arith!s[$4i257__sat17!s7$5S4Ui26!s:&8!s:$6i27!s7&9!s7$7i28!s7%20!s7$8i29!s7&1!s7$9i2:!s7&2!s7$:i2;!s7&3!s7$;i2<!s7&4!s7$<i2=4cstr!s4$=O!uF'3jQ18Q1;!uO$~!s5$!ws$VO2S4WQ3@!s9,XO2O3g01;^S4Y!s=%Q3kQ3lQ3nQ3pQ3tQ3uQ3vQ3wQ3xQ3yQ3zQ3{Q3|Q3}Q3!t'-Z!{-'jO2S4[Q!{?+4XO2S4\!|-1]Q40Q43g01<ES4^!sm,_Q!sb0V!~N24`Q44Q!{{$!{i$Q!{q&Q!{l&Q!{g&Q!{29Q!{,$Q4Hg01=6S4aQ4FO4Q4IO7Q4KQ4Q!yO%!yC%!y:'O!}c,bf!x+%4S4c!xk%!x]%!xR%!xG%!x<%!x1%!w~%!ws'>!x+&!s[%>i2?!s7&!sf%?!x5%S4d!#<&$4\Q1OQ4X!tJ$O2g01=]S4e!#f;&4WO!#^['r!s4$S4f!#<Y+4W!s^$!{@&gO2!xFN4ZQ!wh'Q4_Q!w;'p-0!#TL%!#TR%wQ4:g01>8S4hg01>dS4i!#3,$?MS4j!s1%@6S4kQ!s%'g01@US4lO1O1S4mO1S4nO1S4oO2S4pQ!sf$Q!sa$Q4nO2S4q!s4'lO2S4rO3!zn$A4S4sO2!xu'O3Q!#5j+A`S4t!tJ%B>S4uQ1vf2O2S4vf1Q!s@$!yD'f4!s6;!s[$4O2S4wf3!sE'O4O4S4xO4O4Q!#6g+B\S4y!#679C@S4z!sB;dS4{!sB7f6O6S4|!{%@g01DHS4}!wM$NO2S4~Q!{4/O7S50g01DkS51Q4AO1Q!ts9!t4CEMS52!v1$!t:$1FO2S53!#8<%3iO2S54O3S55Q4GQ!sP$g01F0S56!s[$F!s^'!#k<%2S57O3S58Q4~O3!}1'!tq^!#9n&mO2S59g01FSS5:!tD'WQ3hO1S5;O2S5<!t=&S5=!t@gD!uH+>Q5:Q5!uD'S5?!t,,!sn?53!s^$8!wy'8!s$%!#47:i2@4__x1pB012@i2A4__x2!s4$Ai2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__p!s^%D!}z311f4Q1Of3!#3l%S5@!#;\&8f1!xP&A!#9F'f2O2f4O2O3Q12Q1m!|2$5!#]d$!v/%f3O2Q12f4!sW&5O2!#7j0!s+212@!s+$A!s+$B!s+$C!s+$Df0Q4\Q4X!#Bw+4Vp,1nf<f=p+01Cp,3Hn1O!#6k$4!#77R!#7+$!#6y-Q4eQ4fQ4gg01G:!#;U%!uN&Q4d!#6@d!|C$!#:X2uQ1vf!y_$C!#:]+!zV9!yqL!}4'5>O!y|%5!y|+!yv;!yn%!xh$!x;,0!#Fe%;!v$-O2Q5A!#Gl/@f0!#^~$!wU$2!wUkO5!tY-Q4V!#:b~GfS5DQ4rQ4hQ!#:c&HRS5E!s1%I;S5F!sY$rO2Q4rO3S5G!#:L0kQ4oO1S5HO2S5I!sB'p!sE'mO2S5J!#SF%4s!#]^$!#:\2!#:,1!s632Q!#9t0!y=<0!#57_!#8?/W!#5='KQ54O3!#86'!y{-3O3S5L!#7yN!#7%a!#6q%K!#6q'M!{~I4F!s^$L!#6qI!{y%!#6a$!#6Y$!#6Q$!#6I8!#68-2Q3iO2!#65+1!#65'!#6'04!|n&r!sN&4!#6+m!#DT$Vf=f>p+01D!#6+ri2E2H!vN%Eg01IdS5N!uu$;Q4V!#ES%v!#Eg'f0!#Ef+i2F1z!vc$Fg01JB!sV%!~;aU!uA_O3Q4Wg01JcQ1rQ4VO2O6O4O4i2G2H!#Ii$Gi2H1H!s1$HQ11Q1t!s+$s!#H@+!$-205O!#HI$5PO2S5QO2S5ReQ5!#sL$tQ5Q!#mF%!s1$!sp%5!#mZ&sQ5Pg01KE!#W9-!v=O!v7$3!$/m25S!#Vx&!$$o+5T!#N++5OO2S5U!#N//5V!#N/hQ4aQ59!#N&-!#UM$4OQ4PO!zL%!#N67mO2S5W!#N6&!s+$!ztY=ftg01LR!}g'!}a%mQ1;!zY&O!~N%FQ1bQ3=!{0&1b!#AO%O4O5Q!#so5!vw$X!#qr%1LlS5Y!$57-fnf0O4!t<'wQ1yO1S5ZQ21O3S5[Q5Y!$,H-Q!|P%3@Q18Q3QQ5XO2!|X1f0!ym&\!t{&!}&&P!|z/Q18f0!sc/P!uR+!sU:Q1P!#>&$!sU2!u~&PO2Q5Xf1O6Q3QfoO6!s\$y!sU$g01N>!ui/!~%-!$7V25]Q41!z/-XO2S5^!z/1_!{I04^!si3`!si&2f!s^1a!{uB5SQ5V!#3-[i2I!#T[%!s[%I!yj%O4O6f2!xO+2_Q18Q5Z!$1?$5b!y&$N_Q2^Q1:!v3&5]Q!uZ25`Q!u4K^!~13cQ!}x%2e!v+1d!#EG+!s%+!}y4!#?C$!s+%wf2!#RF+S5ef!#Ep&3O2S5f!#?[D!#?9E57Q5KO3S5gQ!#Nb+GO2S5h!#>v3!stF!s+%3Q!#Pa$i!t&$Q5:!s?-h!#?w'!#={T!vY012Q18f1f!xE$j!v2%!#lH$8Q!s6%!sF%!#=V0!#=D7f0!$#%'!x;-!{J+6p+01AO!#5:$!#=<dIi2J!zw&!s[%J!s+$=!#O#$2_Q24!#E_$2rg01P2S5l!w<%!s-&O2S5m!yJ%!s-$2w!v,$6!s/'!u-'34!sU%3!#FK$1!#Xj$P\g01QKS5nf0f1g01R:S5o!#Gy$RdS5p!sj$FO2Q!s1&!#U}&O3S5qQ!sQ'SN!x?$qg01T8!sN$mO2S5rO3Q5rO3S5sg01TbS5tQ!#gX,U>Q!#5A%!#J`%!#Bl%xg01UoS5ug01VLS5vg01ViS5wf1O:Q4;Q2rQ2r!tH%WJO2g01X2!v'&!uL$XZ!t]$vg01Y@S5x!t5:Q5uQ5vQ5wQ5nf0Q5qO<Q!sSLsO<O4i2K3lm!#i2$K!#io$O7i2L7fv_lis!#i<$Li2M8hyp!s8,M!#9e&yQ1{O3S5yeQ5yg01Ym!s='vQ1!$4A'!$<\$!$B4$!#w9$!$Ld$!$KY4!$KF$!$K;$!$1w$q!#A;&!#AG'!#;/%f0O1Q!$Hh1!s;&!|R$zQ!$HS&!$HC$!$GM$!$+J$!$+-$!$#<$!$FL$!$En$!#yC$!$EG$!$Dq$!$Df$!$D@$!$D5/!t9$!#dN'5z!$D9'!$D-$!$CN/!sR/!u4$5zQ2_O3Q!$AXj!#<:&!#8MW!#xy%KO2S5{!#uk+1KO!#xn'a!sH,|!#jN15}!#uv/1K!#uv35~!#uv/!sh0120S60!#9x/5cQ!#9R&!#\93!#SW+!#SL'Q!#fR+q!s/&5J!s/'E!s+$!#S]$!$?,?2x!$>X72!#T%,lO1O2S61O3Q!#gK$O3S62O3S6!#St$!#Sr+S64!#;H8!s+/uQ1vf6O2S65f6!#;^+f6Q4wO4f2!#TG13!sX&5O2S66O4O4f!#GH'!#<$a!#Qi$!#;r%IO2!#RQ&6!#de`59!s}-E!#dU$68O2S6!#Hs&S6:!#dU`!#hk$ZO2S6;!t;,2YO2S6<!#fygHQ4aQ6;!srg!#>r$6<!#W|%57g01ZIS6=!t7$!#fp$bO2S6>g01ZlS6?!$]3$3S6@O3S6AO3S6B!#g//!t^Dz!tuV!#XG$7!wj+CQ!#m[98O6S6D!#B0J4H!#i:06E!#Xj&!#XnVi2N4__x5!s4$Ni2O4__x6!s4$O!s+$D!#3B812!#gX%S6F!s3$m!s3%GQ12f5!#X{$OQ1Pf6!#Y,%8f6Q1;f5Q5|O!#hh%S6H!#8&&!#YZ%!}}$If;!sZ&!sd$S6J!#Y\=!#YhHN!s+$O!#Yt'12p,1c!$2:%5;O1S6KO1S6LO2S6M!#Cr6Q!$GG%Q16fFp+01Sp+01mp+029p+02F!$Ct$=!w4$!#D:e!s+$Ji2P!#D@%!s[%Pi2Q!s7%3!#Sl$!xX%=Q45g01[JS6NQ16!#:];!#:W-!#:i%!#:],5{Q5}Q5~Q!#9>7!$/K&f>O3Q48!y+:!#9T=!#8N'!s%'5HO1S6OO1S6PO1S6QO1S6RO2S6S!sZ06PO2S6T!s:1OO2S6U!#:=&IQ63O3S6V!#f3,!#f1<!s+-65!#8_'9O2S6W!#9$-!s=$8O2S6Xf4!s5&:O2S6Y!#9,&!#9~37O2S6Zf:!#9~,:Q!#9]$!#9QB6E!#6``FQ5:Q!#8a,[!#6c`h!su$=!vC$>Q6?Q2S!#6B$\!#7jg9!t,$!#8^&S6]!#8ae!#8g'!u,/1e!u,%^O!#{Q&1iO2S6_!#Q7-!#;6%FO2S6`!sM'\O2S6aO3S6b!uig6b!t>$h!#<=g!tp%KO2S6c!#=G+3hO2S6d!#:s~6!uA$d!#?u&HO2S6eO3S6f!#@3,cO2S6g!tU'!v4A!#V^$!#}>'E!s%u68O1S6h!#En7!s$FS6!yF$j!zi+k!#@Ng53Q6d!zB/6BQ6fO!#?xb!#?H8<O6S6l!teB7!wP,!#;O$m!ui+n!t_/!tH96E!t,B!ua$!#3D'S6o!#r3+!#@O^!#@G$!#@?$i2R4__x7!s4$Ri2S4__x8!s4$Si2T4__x9!s4$Ti2U5__x1!#Mq$U!#@x?!s%/2!#eT%S6!$Hg$r!#8_$q!$%}$2U!#@G%mf;O2S6r!#SU&8f7Q1gO2!#4&%sQ18f;!#3h%t!#AW'<!s8&uf7!s:&Kf:!#Rx'1;f;f<O2f=!sC$f=Q!zW%v!sf+8f<O!t>';Q1;f9!#BK%Q1;f<f=!#RA$Q11fCQ12f:!xU$!t-,P!t;%2f:!u?$!#u3?!#BmlR!s+$S!s+$T!s+$U!#C,,!#DH&!%'g%6w!#Bz9AQ1>!#`:,4Q1^!#C4&@fGf~p+01T!#C8'6p+02>p+02?p+02C!#CB$E!z#$!#CBk!s+$P!s+$!#C+&11Q!$J1%6!w%&eO!#YO'2Q1}Q2=O2S6x!s<+6x!wd$!#[Du5[!s2$2Q5bQ24O2S6yQ1!#[%x5ZO2S6z!t>-!u\${!sN$!#['3!sT%|!s7$!#[&$bQ2_O3S6}Q2kO2S6~O2S70O2S71O2S72O2S73O2S74O2!s$[S75f0!w8&6N!#lq>!#GkgC!#Gkd6RO1S76O!uz$7!#G0+!#YJ$!#G%$!se2!#H#'!#Gt'6UQ63!#G[7!#G]B:Q!#GS/6Xf:Q!#G?76Zf4!#G5,3!#G5k!#F`a!#Cz%7O2S78!#::/!tGD!#F'mdQ6^O3Q!#Ee&!#EAn78!srhc!#Wm/!#E'|57Q6eO3S7!#J9$!#Dm'!#BNdi!#BC+!w<+!tB&KQ6@O3O3S7:Q79!#B\b!#BACK!uQ$!#B6&!#B3D!{#A!#[O$i!#H6G!u{%!{I+!#BZt!#BR$!#BJ$!#BB$!#B9P6pQ!#A}$5!#A}$!#As-8!#As+Q!#Af&6uf8!#A\'!}{$;!#9:&;!#A@$f=O2Q!#AU/9!#AU'<Q1;f:!#AU,9!#AU3;!#AU2Q18f:f;O2S7<!s{%7<!#A`~!#A`N!#AOA!#AF+!#AY'6fEfL!$8{$+01Yp+022p+02;!#AH$+02Dp+02H!#AR~!#AR1!w+&!#E\$Q1:!#AZ0!#?2$24O2S7=Q2>!s<%!s1$Q75f0!s1%g01\ZS7>!$-a5!#=a5!#=O-!#r93!#=U=FO3S7?Q48Q!$'25!$IRD!}`A9Q!#f^/7@!#3+'6E!$IJJmf0O2S7A!vr%f1O2S7B!z-/f0!$>{++01\!$IAk!xP/=!w@l!w3%!$_pT!tmAO4Q2fQ7>!$0x-!#xJB!#x>-!yCIGO3S7C!yCy!$Fd%!yC,D!yCVr!yC%EQ!y95!v6&fP!y6~!y67!w3S!v~%!y6weQ2`!#:A$g01];S7FQ5\O1S7G!#Kh+3@f2f1O2!$>Y&]TS7Hf2f3!#8h&S7IQ7H!$3[$!sZ,3!s5%PO3S7!#oJ%Q7JQ7Hf3f4!sa'g01^4f2f1f0O3f1n20010!s#$12!s-%0!$xI&V1b!xG$Vi2W1!$xS$W!#<L%7GQ7I!xK-V!s+$W!~d-!$EM+!{anJO3Q48!$E#D>!#5}W4GQ4H!#@_&6S7K!$lG<!$-i$m!w3&LQ!$rV'7M!$EFe!yQ6p+01IO4Q7H!%Iy0g01^X!#A+&!td%!wG+;f0Q1mO2O3S7!#B4$FQ2af0!x/$N!wdZ!w^8N!w^%1!#Pu05D!$X^'_2S7O!s1&[!s-%`<!$Uu&7PQ5J!$'D%!s[+Q5IQ4qO3!#P|,1!$Y4$7Q!$XS%!#qJI!s+%5f!$kT-!s2/S7R!sA0!$Y123!s65vO4!#Q&F!z/Da!#6i-S!#P6C!#K~a!$Yw$!#Ko$<Q5!#KeL!#>q,!#OBF!uI,TO8S7U!#J'R!y^,1O!#?a%!#9N%3O2S7V!$L=%2Q1;f3!{H&!#@4%!sG$W!#I<%4!$X^N!#:<-!#Ct+fCfW!$gX$dO!}v%!~6k=i2X2Hq!uh$Xi2Y1!s1%Yf1f0O2i2Z1x!#7B/112Z000i2[2R!v^%[!s+$Ei2\2Hr!sc$\Q2bQ4e!#`n&2!#ohQ!%N#,2!%dBGO1S7X!%fd$7Y!tAX!%^Y'!s%MY!tdE!s$AS7Z!u&&!#c9$!#d%4!#O<$4Q1;p,1c!#O<%S7\!%0T$7!#b;':Q18Q7\Q!%lE%7^!sd,7\Q6iO!%eT%7!%9e'?!#k'$7!t<%!#dy?!#dnF12Q7X!%`J$7aQ!#dy1!sC&KO2S7bQ!#e+7!#M8$7\O2S7cQ74O2S7dO2S7eO2S7fO2S7gO2S7!u;$!u/$jO2S7kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~!$kt'!#:;S!#d\HKO3S80!#GhyH!#7}081!#6:'81!#5\BS82!#5M&!$YK%O!#N,&83!#4h-S84f0Q1Qp+02G!#Grw!#ST04eQ7YQ7~!w^x!wQ|EQ1vQ7XO2S85!#:8086!w\,6!#LFI7Xf0O2S87!s3&1!$tw2!wV&?!wV~!wV/[Q7}!wV~3g!$[w188Q7FQ4RO1S89!#EC&!sH+!%8D&22O2Q5O!$dB$1000S8:Q4Y!#Rq0=g01`Zg01a@O2S8;Q4beS8<O3S8=Q11Q5UQ1OQ5O!$do%S8>Q5tg01afS8?!te3@eS8AQ8@!u$$!$a#/8BQ!tx,n!tx40O2Q5X!tx/C!tx$!#[0,!tb%D!tb$^!tb$!%5j&S8EQ5tQ8?!tB3FeS8GQ8F!t]$!%Be%8H!tW-6Q!%;i-!sI&O2Q3Q!tY/I!tY$6!tS,JQ11Q47Q1OQ3Q!tS+K!tS'!t8'LeS8MQ8L!v+1mO2S8NQ7FQ7LO1!v1:mQ1!%E`28OO2Q3N!tg/P!vB1mQ8;Q5WeO3S8Q!tq$2!tq$N!#Bw$2S8R!vF4!t$$SeS8TQ8S!~WXg01c:S8U!#G+U!$/T'aO3S8VQ!$2MS!#?p'!#@KB6K!#?sD!s$7S8W!$Nk'!#58GZO2!#551X!#IKD!#:7-X!#HoD!wm$!$yw$8f0!$,0$8YQ8W!#i1%Zf0!{+$83!s5&!#i=4!#5{-6p+02SO!%E5$4Q7[ei2]3H1!tB%]i2^3H1!tU%^i2_3H1!#S]$_i2`2H!#6;$`i2a2H!#6M$ai2b2H!#6_$bi2c2H!#6q$ci2d2H!#7'$di2e2H!#7=$ei2f2H!tM%fi2g2H!tH%g!s+$Ei2h!$FV%!sI%hi2i!s7&!sf%ii2j!s7&!t'%ji2k!s7&!tH%ki2l!s7&!te%li2m!s7&!u&%mi2n!s7&!uG%ni2o!s7%4!ud%oi2p!s7&!v&%pi2q!s7&!t~%qi2r!s7&!tx%ri2s!s7&!tx%si2t!s7&!tx%ti2u!s7&!tx%u!s+$=Q4eQ1_Q7|!#={~vQ!$md<v!$XH-S8Z!#>;_!~8%!$RM+8!#}t+8[!#QDH!t|&12Q8Y!#_u$!$kq$!{c&\f!$kw7f0Q1^!{L&C!{G'!s+$!#>I{1`Q7{!w|~!w|9!wgb!%?j%!wg,!$%<+8]!wgIS8^!wj+f0!wi&!#dD$!w^5S8_f0Q14!wa&;!wa~!wa/jQ7z!wa~!way!$u{06^O3S8`Q!$Kj057Q6a!#\1'S8a!x,,a!|nS!#|3$0!#},,8\!|~'!}%&!s@+18f2!}8$!}3;QQ14p+02:!xP~!xP-7]Q7y!xP=!x2-!#imR!xP/!#64@5fO4S8b!xcg3Q6AO3S8!#`Y$!%;,'8d!xM,d!#`[Y!#>y&;f1!$_\&2!#6T-;f2!s>'3O2!#`7>6!$#c$!xU$T!%1y%!xU~!xU$^Q7x!xU~!xU+!x[?!%&:$!$:e$6!%Ut0!xja!$4A35K!#gP&hQ6@O3S8eO3!$5p+78O3!~Z-f!y3,f!$1mZ!ux3!yE&!#XK$g!~g&!#fr%!$06+!%%n%!y]%5!%b\$8f3Q1;f4!#`G&8h!yr$!%Ov$O!%&BA!s+$Nf0Q1>!y{&!$-c-p+02PO!yu%!z/~!z/$_Q7w!z/}!%KT7Q!%KO0Q4r!#qP%!%JSAv!$b[2!#p9%4!$uJ$4!#q:+!$BY,!ztd!$u6/WQ2YO1S8iO2S8!$Xk'8k!#pA`!$uA,28O2S8l!t$+m!t$D!$<29|Q!$Wf0!#7;D8cQ6j!#<j$8`!tO&!$;h]!$;D37VQ7WQ11f6Q12f3!$9_'2Q18Q8h!#i@%!|e$gO!$9U:!|\=!$8_:!|n&fTp+01a!$8#$!|K%!|i~!|i$`Q7v!#Bs~!#4x0!$Ld15JQ7Q!$m'C!|a35ff5Q66O4f5!s>'wf5!#MF-n!|_G!{wE!{?]!{/@!#90$!%;x%8oQ!$Gz=!#O=?!s`%j!{le!#9g7rf4O2S8pQ5B!#p-&;!$0G$!%S6%f4!{t$!|+&;!$0$$!s9$!{{RN!#yg,!#^Y,!$\#/!|$'+02L!|$~!|$-1oQ7u!#lS~!#lSV!$#e,7@!#]>F!$?N%m!#ki6!$?K,a!#ko~!#ko+1qQ7t!#3t~!#3t&!#Ol3b!#DCf!#Iy+q!#Cl+q!#Iy[8gf2O2Q5k!#IV>!%E{;p+01S!#Ig~!#Ig+1sQ7s!{q~!{qY!$B-+7D!{qHE!#5-%!{q6!$-m&T!{n~!{n/tQ7r!vo~8^Q!#[%$p!#?E'nfX!#U[~!#U[+5[Q7q!#?8~!#?8?7O!s+$P!$;7%rO3S8r!%?b28s!$;&C66!#?8-!s20!%?]25Q4w!$e3%!#V{$t!#aCb4GQ5!#>O&S8u!#?kB!$:kD!%?',8u!#>gou!%^L$5jO3Q6FQ6G!s9&3Q18f4f5O2S8vO3!#>Pg20!$nC$fQ!#>L%!#>G~!#>G+6yQ7p!{7~!{72!%I478!{/$w!{/4x!{/G!%Ga,S8y!%Gp/2!#Qb76Q65O4S8z!%H8%!{B+!#QZ`!%Fe&8iO1O2S8{!#<C/!#QT_8{!|C$i!srJ!|@Qq!$e[f!xU612f5!$Q,+f6!|T%!#:B$6O2S8|!#CB%!s3$}Q12Q8vf6!$BiN!|b/!s+$Of0Q2_!|k74Q22Q5ZfOfP!|m'!|C%!|m~Q4eQ26Q7o!#;R~!#;R&}Q25fI!#;K~!#;K+2>Q7n!uK<!uE/!uW&!#t5~!#t5Q!$q>$=!s+$!%>]$!#3s%~Q57!#cp+9!&$m+90!#oLQf0Q18Q2<f1O2S9!#t[&!s:&2O2S9!#o9:25Q24f!#yC~!#yC,2@Q7m!zY~82Q84f0Q2?p+01H!#ER~!#ER+2BQ7l!#w,~!#w,}!$||+!#{s+93!zF,3!#vlTf0Q1iO2!$$c0i!#qF$!z@81^!wv&@!zC~!zC/DQ7k!zC~!zC+Cfz!z@~!z@-7aQ7j!uH~88Q8:Q8=Q8>Q!$@]$8BQ8CQ8DQ8EQ!$?8$8HQ8IQ8JQ8KQ!$={$8NQ8PQ8QQ8RQ!$<<'!#yb<!#Aa%!s63!#B/'v!%wp-!#bmG!$<p^!&I@%!%qj$94!$<x+2|O2S9!&>v&Q86!$:lO!#CmWHQ4aQ!#m4'!#A}+6O8S96!#A~J!wD'!$;n+31O2S97!&gO$87!$;g%OQ1P!&F+%Q7X!#{t/!#AN7!$%M$2Cfyp+01G!$<&$!{Q%4Q7ae!s0$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!$o7$d!s+$!s\%!&]G$!$;=%!s+$!&\[$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!%sk$q!s+$!&[V$s!s+$!%sX$!$9S,2JQ7i!|Ql!&f1%HO2!&f-,HO!&f-'I!vs1!&f'0H!%o32!&f$0!sb/120!}e0!$VD'MO3S98!#94{!{w%!%5?5!#9iH!#AA-G!%</%!sv/!#9kR97!#9d/2I!#9dACft!#9a~i2v!$Aq%!u2%vi2w!s7&!u=%w!s+$!z6%LQ7h!#:'~!#:'&Kfi!#:'~!#:',bQ7g!#:'~!#:'o!#:-<!#9|/3Q7R!$q5>v!$/W0!#:;~!#:;'2y!#:;$9Q5:Q!#:0~!#:09!#V}%d!$Ov+!#De'6!$pe\!#:>,2yO2S9:!#:>64O2S9;Q9;!#:D%!$p]R2CQ1QQ2Kfhfu!#:U,!{o%4Q7b!#:U~!#:UnQQ7f!#:UrO!#:U/O!#:U+P!#:U>O!#:U@P!#:U=!#:H~9!#:HkN!#:Hf:!#:H0P!#:HAKfc!#M'~!s+$v!s+$!#:2-RQ7e!#Yb~!#Ybw!$4<$~Q5!wj3S9<!#4H+<!$IuU2<f0!#R/+91!wx@5p+01M!#R$~!#R$,VQ7d!wo=!w]/!~h4!#y={6o!w4+6o!#y=F12f0!%g5&f1!'/%2@!vv$p+01L!#@N~!#@N,cQ74!#6Q<!vU-!#6]@!vs:!%OD5!#n\'62!#nN29=!#?}?!#R{&5f!#vO-!%|^4!#vW'!$7K%!$76~!$761!}j?6`Q5!&2xN!#no?5Q5:Q6`!srK!%W<9!&3?;7O6!#95J!%Vk$8c!#8r'!#oUe!%Ul6!$8Y%2f4!$Qb&7Xf5O!%T4'!&2G%5O2!%T|$!%TG&5Q1;f6!$KH%!#Ao?!#Au7!s+$!#oi-Df0Q!&2$9!$A}1!%S:&?!$B/$!}V%!#yd~4eQ6zQ73!#yd~!#ydB5IQ8w!$B23S9>!~9H!#y9+8yO4S9?!~<<6!$%d$9@f6!s@4!s6%65!$LR2!~cE!#J>Y5:Q!$LX'!#K2b5:!'3V,!}8N4~!}8-S9A!tV`!#r&$!$N,%9O2S9B!uUg57!&s@+9B!'+,l!%RJ$!&D~g!$Pw$!x<58]!vv%C!#}byQ1P!#ti$D!&dI'f7!#KH112f1!#5I$!$/K+6f7O2S9EO3Q8|Q8}!#~U$6O2S9F!#5BcOf0!$/]%!#5E45ZQ25f;fI!$/v+!#58~!#58+{Q72!#H~~!wc5vQ!#4m:!s+-66f7!$/A,!s2/!$/M87Q6Z!sO%w!#@T6!sR35!s{2!$bRl!$/p%!#Jq'KO3S9G!}Oh!$[X'ZO1O2S9!#6%${!t&g9H!$1&|!#3$@iQ5:Q!v?+O!%p3mQ!z;812f6Q9!#A'$!~N%!~_&7Q18!$Rr$!$1o'!&2>&m!s0+8!~m%!#OA%7!#A:g!%n5%f0Q24!$2-95!$2-%C!$20-!~I%!#P6~4eQ2XQ71!#A9|!%t_8!&\>?66!#?p-S9I!#x'-!~V+8z!~2Q!$e$g!$Pc+9J!suC!sHE!#?:E6e!#=<g!$3+$eQ8eO3S9KQ5!&#p~1!&Yj'!&H2'!&YLL!um$g01c^S9L!s7$g!%ZP-!#3E+!#3Ge!%|<96FQ7W!#MT%3!~w-8Q1;f7!$qS&9M!#Me58O2!&Y'%f6Q1xQ18f7!%|M$mO2S9N!#3SE!#3YN!#Ms3!&Xi%!#Mz'6Q1!#?U%W!#M{0T!&Xuw!s+$!#3h4]Q70!#3h~!#3h6!s%+!&6y2TQ6VO!&W@G!#4#$!#4A$Zf9!#Y:=65f9!&7,$!#rS&6X!sW1O4S9O!#4Q~!#hh+7!|>$Q!$hv/!#5Pe7!#47l!#4='!&6q/!$}V'6aO3S9P!#6h'Q!#4Pw!&SG$gQ6`O3S9RQ5:!$/m,!#D/@lQ!$l9/!v1h3Q6g!u~/9KQ9R!&Q<y;O6!tbB!&\c$!&5v+S9S!#7eI!u3%!#7`$i!zH%!#z0%\!'Bj$:Q!xI+!#7s-!#D>f!s+$!&5K-!&5EC2Q1rf8O2S9T!#83%!#7Q$f6O2Q!%jn$!&P3$5!%6x%!$pk+9f:!#8;+;!$pk-8f5!&O$$8Q18f9Q1;f8!%+$,:f;!%+$&1f?Q12f9!$zW09N!vK$!sc&\O!&5-R!#EeI!s+$!&4t-!${53!&O32!#9S$Q!#9V-!#9S$R!#9S':p+02Lp+02P!#9X$A!x3$!#RC~4eQ6|Q6~!#`U~!#`U0!$Zg4!%+v:5Q5f!${@-!s=+9I!#_HH!#]/b!#\0,53!#\07!#ZA$!$b?h!#Z+$!&s-0!%tc+8!#Z,$!$bZ+2!$bR$!{1Y!#Yb%!#Y_61}f;!#Y]+!yt%!z@~!z@$}Q2k!z@~!z@3!$j2+!$i7bK!#Un~!#Un@4G!#Mg+!#8R^!v<3!z0'8g!$i^0Q18!%%-$f5!$i[j_!#Tf%P!$i[~!$i[31LQ2j!z+~!$x1XT!xg+7T!#}rHQ1K!&$s'K!$x86!#9r%p+02K!#}x~!#}x+2bQ2iQ2`!v|x!$Gi'L!&2V$!$?Us!s%+!&3O0Q!&}8-4p!$3p$!&36'!'e'06QO2S9U!$wH26TO3S9V!s=35IO3Q4qO!&]R&!%A~$!t&+!se,SO3!s:&9V!sW&!#u\,!tQ'!':>/mO2Q!'9T$!sr177!s:+!u%%76O2!t''U!tB-UO!+;G-!&5R&O2!&5VJ!#ux14wf2Q65O4!':3$!#]$39@f6Q9?!#v7]7K!#XsK!'g9159!#gd%6h!#<P$;!'NE-!#?%B!s=:J!t\[4FQ4~O3!#uh&GO2S9W!t_N!&7yD!t_@9W!&?y/!srC!#S}a6;!t<9!&7f&!#LLdQ!~>57!'K7%f!%ts+f6!$>-$!#:y&Q4T!#BZ,!'ic%6O!%Ou$!sJ'!&8w$!$u,-1PO3S9XQ8|Q9XQ8}Q7;!#C#=!#KDUf0Q8OQ20Q5X!#<@+3N!#<C'f3f9fLf_fap+01ep+01n!#]?&Q2aei2x3H1!$;J$x!s+$!$Gpd!#9Ew!$F-$Q4eQ2cQ2h!#^@~!#^@6!$8,4v!#j[0!#KJ$!$7O~!$7OG!#i_%!'/TK!sr?7:!#iQf5M!#i#0!$$[$O!#hC~!#M%+!}V$Q!'B0$6If:O2Q!$$%f!s+$!$6K<!'AJ&!#gV'!#gQ3!#t;~!#t;+dQ2g!#gQ~!#gQH6V!#gF:!#fCf!|>E!#cy~57Q6gO3S9YQ!$@b/!#;&@`!#cyoi!#cn0Y!#cnK!#beKi!#bG;!#bE~!#bE9!#b;%m!&p7'8Q!'M]$!%r:-4!#b@34f8!$B<'f9!#b@,8vQ18Q9MQ1;f5f9!#b++>Q12f8!#b+,9E!#tg%!#a|N!#avk!%U31!#av+!&oc,T!#aq<@!w_$!#3x~4eQ2eQ2f!#SQ~!#SQV!'&R,!&gdDS9Z!}Y$p!&g]1S9[f0Q22fA!#S@~!#S@%!v_}9ZQ!u?%0fB!u?~!u?&!$F8&!s$kQ75ei2y3R!$qT%y!s+$G!s+$Hi2z2Q!'ZP$zi2{2_H!s2${!&Wq$!&Wl'10121!&h0&212!sL&i2|2Q!+D_$|!sXCi2}3HAB!s3$}Q1{f0!%r&%Hi2~2Q!#Gs$~i302Q!tv$30i312Q!z+$31i322R!v{$32i332U!z8$33i342U2!s2$4!tP?012Hi352U1!sR$5!sR=i361U!t7$6i373GS!v<$37i383_H!sq$38!se'11!t9;93GS!tr%9!t:+!sS:!w82!sy<:3GS!u5%:!sS?!vq$3;3GD!u0%;!u%1!t-=<3GD!u%%<!u%k=3GD!u%%=!u%C!tt%i3>3GT!tT%>!tTk?3GT!tT%?!vWE@2X!yf%@i3A2X!s^%A!{DD3B2M!z^%Bi3C2R!{|$3Ci3D2R!uE%D!sjEE2R!tJ%E!u1$[!sXEF2F!zQ%Fi3G1F!s1$G!{oEH3R16!sS$H!sSC!w'2!tX<I3_H!u3%Ii3J3PG!ux%J!s`'!|9=K3_H!w,%K!sSC!sL$8!y-e!u%%L2P!ts%Li3M2P!wm%M!yfEN2P!u`%N!sREO2P!uR%O!v#EP2P!x;%P!u2EQ2S!u2%Qi3R2!#3q%R!xhES2S!u2%S!sRET2!#3v%T!t^Co").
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

Lemma sa_consts : forall (m' : mem), munch W m m' -> wmono asegs m m' -> consts_rep L m'.
Proof.
  intros m' MU WM. apply (consts_rep_frame L m m' (ART_consts Σ m HA)); [|exact WM].
  intros a Ha. apply MU. destruct (Z.eq_dec (bv_unsigned a) (T + 0xc60)) as [E|NE].
  + apply (disjoint_outside W (T + 0xc60) 1); [|lia]. apply sa_Tz; [lia | lia|]. cbn. split; [lia | exact I].
  + apply (kv_consts Σ W TZ IZ_A sa_img sa_Tz sa_grant); [apply dsjb_all; vm_compute; reflexivity | cbn; split; [lia | exact I] | exact Ha | exact NE].
Qed.

Theorem segA_ART : forall (m' : mem) (D' : depot), munch W m m' -> wmono asegs m m' -> qhdr3 m' M n ->
  rw_cells asegs m' (shad (M + 16)) [CB (Z.to_nat (ru8 n / 8)) (repeat (Z_to_bv 8 253) (Z.to_nat (ru8 n / 8)))] ->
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
           { intros Hr. pose proof (Hl Hr) as X. unfold lch in *. apply (rw_cells_transport asegs W m m' _ _ X MU WM).
             cbn [cells_size csize Nat.add]. exact (sa_lch Hr). }
           unfold pshadow_quar, pshadow_alloc in *. apply bytes_at_app. split.
           { apply bytes_at_app in B1 as [B1 _]. apply (bytes_at_transport asegs W m m' _ _ B1 MU). rewrite farun_lenZ by (apply Z.div_pos; lia). exact sa_sh1. }
           rewrite farun_lenZ by (apply Z.div_pos; lia). rewrite <- K15. apply bytes_at_app. split.
           { destruct SH as [[_ Hb] _]. cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. unfold fdrun. exact Hb. }
           rewrite fdrun_lenZ by (apply Z.div_pos; lia). rewrite K35.
           apply (bytes_at_transport asegs W m m' _ _ B2 MU). rewrite farun_lenZ by (apply Z.div_pos; lia). exact sa_sh3.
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
