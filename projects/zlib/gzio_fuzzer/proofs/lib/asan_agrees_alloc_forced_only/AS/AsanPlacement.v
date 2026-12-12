(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/jsoncons/fuzz_ubjson_encoder/proofs/lib/S8/AsanPlacement.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 7 of its 187 lines of code are new or changed and 127 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/AS/AsanPlacement.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Monad Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import AsanCeil PlacementSearch.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AsanPlacement () := KReplay.lz_vm "##avI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2AS=AsanPlacement3Gap8scan_inv!tP,4Init5Logic3and00!sA82eq00C56Stdlib6ZArith6BinInt1Z6moduloC4ELinuxProcessSemantics?!s<25State9page_sizeK!v,?1!tD<2leC9!vIj8AsanCeil>bottomup_floor!tK<3add!tLl!wo1:gap_weightC4!tM&5Lists4List6filter!wm29Datatypes4pro!x5$5stdpp9bitvector;definitions2bv00!w>>N02!sD=8positive!sKI3!vFz7live_at!xsu=!sD%ceiling!{w9or!}`~ap6gap_at!}C:x00C!s@2Peano2ltC!y-;6length!wSzDfg_!vT0_val!~7@!yRH1!xKuB!~@1_val!v2zA!~#,_nonneg!~-+9micromega9SatDivModCZ_mod!sP&!sW'!#4-:>pow_pos!sNC2lt!#4r<pow!yw84True!#8>=:pow!tGC7div_modC!#9`7no!te>mul!sC=div!sC<=mod!v3$bound!sMAneg!sM25!wV$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!#7;;list02I!xn5:ZM!s1';!tv%!z?$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!taK4!sO67EnvRing3Pol01!#3u?3!wbB1I!sFA!wV76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vbC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x<8!t|34K!t|L1!xb>5PExpr!{bF3Op2!spG1K!urA!sF=6option!tZK5!vCF!sJG3!sJF7!unE3!sIE5!uOI!spF7!z><8B!u&&!sH6!#3C,CZ!sT$Checker_soundK!#A\8q!~3?bool!#G%-!sF81!tZA=!tZ0!sR6!}}&4f!|h5!ts%5False00!#Jizfg_u64_litC!#J-?;bv_unsigned!sPA7Z_to_bv!#OSP;region_free!wt9o!}75!#QL,1!woB2!s{<2!#Fo}!uK-_false!#Nn62In!u3=prod01!vjQ:iv_overlap!#B;76eq_ind!#J#;4andb!#B?<ltb!u=+4Bool!s'$=andb_true_iff!#U`<ltb_lt!uGQ?page_round_up_Z!wxl?!wt+SearchB!t72_ge!#Fb<mul_div_l!sJ=3sub!#IIBdiv!#II0!#5zD4!x%<3fs!#OG<3s!#Fr=!w_$ge!{sz@live!#LY&step!#789x!#O7m!xK3G!xK3al!#4}%!w64;ZifyClasses7rew!{9Aof_nat!smB5mkrel!#9e;3nat!#Mg44Znat5Nat2Z6inj_!#Nj4!sH-9i!#OS&".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Lemma fg_u64_lit : forall z, 0 <= z < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. rewrite Z_to_bv_unsigned. apply bv_wrap_small.
  unfold bv_modulus. exact Hz.
Qed.

Lemma fg_alloc_ceiling_val : alloc_ceiling = 0x7fff7f800000.
Proof. reflexivity. Qed.

Lemma fg_region_free_false : forall maps lo n,
  region_free maps lo n = false ->
  exists b s, In (b, s) maps /\ iv_overlap lo n b s = true.
Proof.
  induction maps as [|[b s] r IH]; intros lo n H; [discriminate|].
  cbn in H. apply andb_false_iff in H as [H|H].
  - apply negb_false_iff in H. exists b, s. split; [now left|exact H].
  - destruct (IH lo n H) as (b' & s' & Hin & Hov).
    exists b', s'. split; [now right|exact Hov].
Qed.

Fixpoint gap_weight (nZ : Z) (l : list (word * word)) : Z :=
  match l with
  | [] => 0
  | (_, s) :: r => bv_unsigned s + nZ + 4095 + gap_weight nZ r
  end.

Lemma gap_weight_nonneg : forall nZ l, 0 <= nZ -> 0 <= gap_weight nZ l.
Proof.
  induction l as [|[b s] l IH]; intros HnZ; cbn; [lia|].
  pose proof (bv_unsigned_in_range 64 s). specialize (IH HnZ). lia.
Qed.

Definition live_at (c : Z) (p : word * word) : bool :=
  c <? bv_unsigned (fst p) + bv_unsigned (snd p).

Lemma gap_weight_filter_le : forall nZ f l, 0 <= nZ ->
  gap_weight nZ (List.filter f l) <= gap_weight nZ l.
Proof.
  induction l as [|[b s] l IH]; intros HnZ; cbn; [lia|].
  pose proof (bv_unsigned_in_range 64 s). specialize (IH HnZ).
  destruct (f (b, s)); cbn; lia.
Qed.

Lemma live_weight_step : forall nZ l c c' b s,
  0 <= nZ -> c <= c' ->
  In (b, s) l -> live_at c (b, s) = true -> live_at c' (b, s) = false ->
  gap_weight nZ (List.filter (live_at c') l) + (bv_unsigned s + nZ + 4095)
  <= gap_weight nZ (List.filter (live_at c) l)
  /\ (length (List.filter (live_at c') l) < length (List.filter (live_at c) l))%nat.
Proof.
  intros nZ l c c' b s HnZ Hcc'.
  induction l as [|[b0 s0] l IH]; intros Hin Hlive Hdead; [contradiction|].
  assert (Hmono : forall p, live_at c' p = true -> live_at c p = true).
  { intros [x y] H. unfold live_at in *. cbn in *. apply Z.ltb_lt in H. apply Z.ltb_lt. lia. }
  assert (Hle : gap_weight nZ (List.filter (live_at c') l) <= gap_weight nZ (List.filter (live_at c) l)
                /\ (length (List.filter (live_at c') l) <= length (List.filter (live_at c) l))%nat).
  { clear IH Hin. induction l as [|[x y] l IHl]; cbn; [split; [lia|constructor]|].
    pose proof (bv_unsigned_in_range 64 y).
    destruct (live_at c' (x, y)) eqn:E'.
    - rewrite (Hmono _ E'). cbn. destruct IHl; split; [lia|]. apply le_n_S. assumption.
    - destruct (live_at c (x, y)); cbn; destruct IHl; split; try lia. }
  destruct Hin as [Heq|Hin].
  - injection Heq as -> ->. cbn. rewrite Hlive, Hdead. cbn.
    destruct Hle as [Hw Hl]. split; [lia|]. apply Nat.lt_succ_r in Hl. exact Hl.
  - destruct (IH Hin Hlive Hdead) as [Hw Hl]. cbn.
    pose proof (bv_unsigned_in_range 64 s0).
    destruct (live_at c' (b0, s0)) eqn:E'.
    + rewrite (Hmono _ E'). cbn. split; [lia|]. apply Nat.succ_lt_mono in Hl. exact Hl.
    + destruct (live_at c (b0, s0)); cbn; split; lia.
Qed.

Section Gap.
  Variable L : list (word * word).
  Variable nZ : Z.
  Hypothesis HnZ : 0 <= nZ.

  Definition scan_inv (c : Z) : Prop :=
    c mod page_size = 0 /\ bottomup_floor <= c
    /\ c + nZ + gap_weight nZ (List.filter (live_at c) L) <= alloc_ceiling.

  Definition gap_at (c : Z) : Prop :=
    c mod page_size = 0 /\ bottomup_floor <= c /\ c + nZ <= alloc_ceiling
    /\ region_free L (Z_to_bv 64 c) (Z_to_bv 64 nZ) = true.

  Lemma scan_ok_or_step : forall c, scan_inv c ->
    gap_at c
    \/ exists c', scan_inv c'
         /\ (length (List.filter (live_at c') L) < length (List.filter (live_at c) L))%nat.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanPlacement ()) [] "#'7Zp%1p%2p%3p%4p%5p%6p'2p'3g0000S10g000NS11f0O1g0022S12g002MS13Q!sE$2gS14f1g003GS15O2g004?S16O3Q!sR$4]S17g0059S18f1O2Q!s5$6ZS19Q19f1p,2nZ!s^$77S1:!s5$g008YS1;g0094g009Tg00:7g00:US1<Q!s%1g00;:S1=O1O1S1>O1S1?O1S1@!s7%AO1S1BO1S1CQ1CO2S1Dg00;_S1Ef1O1p,1LO3O2!tQ$=>S1F!s2&>^S1Gg00?8S1Hf2!ux$@ZS1IQ10!s%$2Q!v8+A4S1Jg00ALS1KQ1DQ1;!s+$Ef0!t0,S1LQ!sD23!tN/O2i202c'pB0120O2O2f0Q!w/$Q14f3Q15O2Q!vx&Q17Q18f4!vn$Q!vi%4!vi&Q!vd&!t5,4!t5'S1MO2S1NO2Q!u^%!sq,5!sq/5!sq<5!sq,OO2S1P!sq&Q1GQ1Hf6O1Q!v@5Q1JQ!us57!sq,Q!uv%!up1!te$7!te/8!te<8!sr,R!uN%F!x3$Al!v`'Fg00CXS1SQ!yW4!s%Vg00D6S1TQ!s%9<Q!sA<!s%5!zw&UO1S1VO1!s$1S1W!s93!s$[S1XO3g00D[!v2'8Q!v,K!uM/!s+z!u}&YO1S1ZO1!s$wS1[!ux$F@!yU2;!yU,\p,3HnZO3!z5$6!z%,\!~v&GiS1]f<!}E&7Q16f<O2S1^!sW'5O2S1_!s4'4f>!s9$O2pB1000!s+%g00HZ!wD'!up&`!s6$AO1S1aO2S1bg00IBS1c!sn$`!t<'Q1aO2Q!s<$g00I^Q1`!s9$S1d!t21S1e!sX'`O2S1fg00J;S1gg00JW!s]%f1O3pB0000i212Ha!}8$1S1hQ1fQ1g!sf'!t$/!sF$ig00K;S1jf?Q!#8E%K\S1k!yp'5Q16O3S1lO1S1m!s<%f@Q19g00L5S1nQ15g00LRS1of@!v?&Q14!s2&S1pO2O3!vJ+LoS1q!sB&!uq%!sM&r!#4o&!w0$A!s<&s!sL&s!w@0g00MVS1t!sM&!sH$!tv$2S1u!sn$!s7%4fB!sn&v!w:&v!sL$!sn-N=S1w!sM&Q1!#3j'ofC!#7L+!sS,cS1x!s@+!sS+4fD!t5&yfD!sU'Q1o!s=+z!sM&E!s6&{Q10p-0p-0!#6^&!s%3g00OIS1|g00OiS1}g00PUS1~g00QAS2!sI&QjS21!s1%RSS22Q!s%4g00S2S23!zV$24O1S25O1S26O1S27O1S28O1S29O2S2:Q!s~$Q!sy$Q27O2S2;!s:16O2S2<!s:12Q!t,$2!s6'3O2S2=O3!s$%g00SQS2>O2S2?Q1|Q1}Q1~Q!u8'T=S2@!s1&f!s-%UG!|V%2S2A!sz'8O2S2BO3S2C!tK15O2Q2=O3S2DO3Q!t5%E!t5&!s/,?!s/4!sJ>!s\Y!sJ~!sJ4!s8?g00UeS2FQ1}O1!wK'!s$Wg00VES2G!so$g00VeS2H!w:$!s+,g00WCS2IQ10f!wi$Jf4g00WaS2KQ10O1O4f2Q!sF%!yQ$LO4f1!sh'!s=$5O2S2Mf3!s5&!z3$NO4O4g00X?S2O!sn$g00X]S2Pg00YAS2Q!s;'YlS2Rg00ZKS2SQ2Sg00ZkS2TQ2PQ!sL&Q2RQ!sB$Q2Tg00[KS2U!sB;oS2V!uM%\ZS2W!}A$UO2S2Xg00]=S2Yg00]dS2Z!sA$!uI$[!ty$^GS2\O7S2]g00^gS2^Q2SO1Q!t:9Q!t5$Q!t0&T!{V+_Q2Y!s<'=O2S2`O4Q2\O7O8Q!sx+!uP8!s=<]Q!tYO?O2S2a!tT$[!tI&S2b!tL]!tA@Xg00_IS2c!t;,!t6'g00`0S2d!s|WQ2cQ2_!sw&g00`TS2e!sX7f:O6S2f!v|_!tX@[!tX$X!uQ2Q!uL;!tr9;O6S2g!t8B_!t80!uG]g00a8S2h!ya:O6!ycJ`Q!|8$a\S2i!|^%b?S2j!wf'aO3Q2_O3!{CM!w-Ag00bbS2k!{+'YO2S2l!z~+m!t,a!sz%>O2S2n!|$$!~[%[O2S2o!xK4!t0]<!~h+1S2pO2S2q!t=-XO2!uG+r!t=ai!s+-`!tL-!#43%sO3S2tQ2lO3Q2kQ2q!uZhn!sr$`!srh_!#4O/!ySb!tf$s!}[K!srF!uZ'S2u!|5Ecg00cI!s4$!xV%`O2Q1B!|&+S2vO7S2wO8!s$9g00cl!t2,TO2S2xg00dNf0f2g00e@S2yg00eZS2zg00f:S2{O2Q13Q!s6%Zf0f2O2Q2{O3dg00gF!tV$6f1O3O4S2|i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#Uf$6i274__x3!s4$7i284__x4!s4$8i294__x5!s4$9i2:4__x6!s4$:i2;4__x7!s4$;i2<4__x8!s4$<i2=4__p!t>%=i2>4__p!t>%>!#H2@!#L:%6!#LO$2}!s6&3f1O3S2~!#I=&!s;$7!sK%3!s6'9!s6&1!#N_%32Q1cf8!#>R$3!#Zv$cf9f5O2f;!#K5&!#L^$f9O2S34Q12f=Q1cf6f:!#KX+!t,&:!t,&5g00geS36!t5'7!sG&5Q19Q1nf;f<O2S38f7!#M|+!#R%%!t5$9!t~,[O3!s3&<Q1XO3S3:!#Z-,f9O2f<O2f=O2Q17f<!sf%;!sY,!t_$<Q1^!uS$^Q1cf<Q1dO2O2S3=!#Qe-!s+b125!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!#\Y%6f1O2S3>Q17f1!wX$f2Q15Q1F!#\\4G!#`E+Q18!#cJ%fGf3f4f5f6f7f;f<f=f>f?fC!#VN%Fi2?7__arith!{Z$?i2@1r!s1$@i2A1q!s1$Ai2B2H3!s2$Bi2C2H2!s2$Ci2D2H1!s2$Di2E2H0!s2$Ei2F1H!s1$Fi2G6__sat!sM%Gi2H!s6%!si%Hi2I!s6%!t,%IQ3=g00hBS3?f=Q1]f=!#QZ%!v,$!xA$!#Wm,?!#SS/!yK'bQ1eQ1hQ1iQ1j!#TP'!#UH&A!z/%!vf$o!#S~%O2Q1s!z6/q!#T?'!#T|-v!#TP%v!tE0Q1t!#S}'!#Tb0!#Sf$S3@!u7%3@!#Tb/Q1w!#T04z!#TV,Q1x!#T#%!sG-{fE!#TG-!#T7%3A!sC$4fF!s6&B!s6$!vV'G!u/$fG!{L$!s=,HO2S3CQ1cfH!s@$S3DO2f!|[%6fI!s[%J!sA$f=f1O1!wC+f5!u<'S3EQ10Q!#Nf%Q!#M}%!#Ls%1O2Q!#Lg%!#:s;v!#;=Cu!sH,wO8S3FO8Q2xQ2|!#7o$!#7c$!#7Z$!#7R$!ur$cf0!ue%3>!uh,!xX$cf2!~M&!}f5f0fMf2f3O3!{w'J7!z^$67!s7$Ji2K2H!#8&$Ki2L2H!tB%Lf1f0O2n20010!s#$12!s/&!|]%!|X%!|R%!|L%!|F%!|@%!|;'M!t;&5!s7$Mi2N!s7&6!s7$N!tR%O2!x|%g00idS3GQ1Bg00jNS3HQ1Bf=O2O2f=O3Q3?!#3+%]!#a$%!u}&>!|V0p!|OAA!|O2B!|O0B!|O+v!|O1B!|O5!{o%c!{o$!|O2C!|O6y!t~&y!|E4!{|33A!|E2E!sG3BfF!|E/!|5'!#m,$4fG!s6&J!|E&3CQ3D!u/+!#lQ'c!vm&!yS$f;!vl&!wV$cfK!|7/3E!#=IB|Q!#\/,Q!#]J+!#[^'!#]H'<Q2D!#Ws&!#[`$3K!sf&!s/~!s/@!#Z5G!~k,!#Ye2Q2Nf4Q!#YQ/!#YG/!s+%Jf5!sJ,S3Lf3!s5,O4!#3_C!s=:b!#OaIsQ2YQ2nO!#W^b!t>K!#Y9'>O1S3MO2S3N!#Wf03O!#U6yaQ!#Wa6!#JYX!sr%!#KM+!#W<~2cQ2a!u+Kg!x^E!su-!u+_!#Vt9b!#VtK!#TL$!#R6$!#Vj$aQ3NO3Q2s!#VjNm!#QSf!#UoK!#TzmnQ2`O3!#Tgr_!sr$n!srhs!#Tg83F!#R;8!#@=@!#Pa$!#PY$!#PQ$!#PI$!#PA$!#P9$!#P1$!#P%$!#OyG!#Ol'2f4!#;@'32Q!#O9,4!#O9/!#O/,5!#O//!#Ni'8Q19Q38f6!#>#,!#NV'8Q1[O3S3PQ!#NL-;f8!#NL0!#OM%Q!s\&;!#NL%R!#<9%;O2Q!#NA~!#NAU6O2S3SQ17!#Sf$2S3Tf7!#ND:N!#ND+fNQ18f!#>z$f8f9f:f;f<fBfCfDfEfFfJ!#ND&!#E@$!#Ca$!#E/$!#E%l!#Dv$!#Dk6Q3GQ1BQ3HQ1B!#@o%S3UO2S3V!s5%3g00k4S3Wp,1L!sN%f?O2Q3UO3Q2zQ2yQ2zf0!sv%2zQ!sO0@!sO&f0!sS%!sI6BO2S3X!sL$S3Y!sO$!$1#$C!$1#MD!$3t0!vW$0O2O2i2O5Hfree!x=$Of1!tQ7A!tt&S3ZQ2{!uh%nQ1HfB!tQNC!tQ9S3[g00lHS3\!#Nz&vQ!$5A0!ux$]!s6'9f!wN'Q1FO2S3^!u%'Y!tk$S3_O2S3`O2f>Q3\Q3]Q3`f:!s1$^Q3_Q1]!#HC'!zx$B!#I\/y!#I\@E!#I\1F!#I\+3IO2Q3B!#IU0F!#IU5!#G/$Q3J!#IU3G!#IU54fH!#HD%a!u%%3a!#I_3H!#I>11ofI!s9&!#If/I!sN34f!tS%fJ!#Im-!s:%!sG&K!s3,!vP'L!u7$fL!#S-%!w[$M!w[/f?!sP&N!sP%O!#Ij_;Q2DO3S3b!#IL%c!#H/&!s/~!s/?!#IL]IQ10f4O2S3df2!#I7+6!#I$-!#IV2N!#IV-!#ISg3O!#B@O!#iW'3e!#Ct[!tAL!#IV$ZO2S3f!#>|/!#GEx3N!#IKl!sr&n!#IK~!#IK-3N!#IKjn!su0!#IKt3O!#yAO!#IK/3NQ3fO3Q2n!#y7l!#GUml!#Iu/S3g!#IVftQ2q!#IK%_!ttk!#tX-3h!suan!#Sx1i!xKJt!uI0S3j!#I|~!#I|V4f1O3S3k!#;R%!#J#06!#J#:7!#J#85!#J#%8!#qa3:O!#E4%f:!#q^%!#J$&7!#J$'9O2!#qN$8O2Q3<!#<U%:f;!sF%S3l!#ILC!#Ij|3SQ!#IV'!#IS2R!#pq06Q1F!#IT$R!#IV,FfGfIfJfNOD!#IN~!#IN4f0O4!s$$!#z3$O!#Dk&Zg00lcS3mO3g00mC!#F]&3[g00m]!#G4$XQ3Uf0O4Q1IQ1C!s%$!s/+2g00oIS3nQ1Dg00o`S3o!sB%!u?$4!$K+%3p!t@%g010@S3q!#H1%DO2Q3U!sP%Q2{O3O2i2P1s!ts$PO2i2Q1b!s3$QO2!tM8Q!t$'Q!s{+E!s{5!sv'!sq%!#I3KE!#I38f0!tSEG!tS=!s`1nQ1DQ!vR+2!vR,!sx3H!sx%2!sx4!uELI!uE@!tZ44!tZ=J!tZ%4!tZ-!sg65f1!sg;K!sg%!sH$!sg$!u;LM!u;<!tL27f3!tL;N!tL%8f4!tL&g0119S3rQ!#RX0fOO2!#I{%!z{&1US3sg0123S3tf0Q19!sV%f:O2S3u!s3&6O2O2S3vO2Q3tQ3uQ19f0Q3V!u%%!t@$i2R1z!u3$Rf0fOfAO6!tt'sQ3tfO!t%,9O2S3w!s3&5!sj&3tQ3wQ19fO!s~1Q!u;&V!u++!sw&Q!sw,;O2S3x!s3&7!sw-xQ19fQf0!sv-!tq'!#4z$!tt3PQ!u[1P!#L}%!t],2zQ2z!xB$!s]&!#56$!xb&!s=&f!s6%S3y!s6&1!s6&z!#9U&S3{!yw$!#V&%f0!z4+!s}'2!#yF$!s]$|!#:2&|!t1,3!v=&!#RH'g012P!t\%f1!#6n/!s-%0i2S2b!yw%Si2T2b!$0K$T!uJ&3{pB112S!s+$Tf0Q3tfR!w',<O2S3}!s3&8!v1%S3~!vJ$}Q19fR!vJ+S40f1!v,-Q3~!v>&!s4$4!uc,!sG+tfS!t9,=O2S41Q3w!w=,!sM'Q41Q19fS!t:+!|{QU!#38<!tV'U!tV,?O2Q3x!tS6!sE%@O2Q19fV!tZ3!tW+!sy'!wZ$S4!sF'c!xJ%S4!#?4%S44Q1c!y^&!s[+!sJ&5!xq%4!$2i&47Q46Q1cf3f2!xh-31!t4'8!xk;U1m!uf$Ui2V1n!s1$VS49!t~&44!xf$U!s+$VS4:f0fX!v%,BO2S4;!s3&>!xS%<f2!uE%XQ4<O2Q49Q4:f!#3w%fDO2S4=Q19fZ!#_W&4>f3!sX$Q4=Q4>O2!sQ&E!#4B$4;Q1!uB$QS4?Q19!uH%O!$X8$14OQ19!v4'@O1Q17Q4@Q4?Q4@O1O2g016;g016_S4!$-t$9!vB%S4B!$dT9A!$b;14CO2!sQ$!$AI$4DQ4CQ2y!tj$?Q4BO1S4E!#Cz'1Q4EO3S4FeQ4F!sM&!uF%FO2S4G!sO+3Q4GO3S4HeQ4H!sO0KO2S4I!sO+5Q4IO3S4JeQ4JQ1]fb!#]w-bO!$2,0d!#\f/!#3$%!#]~1e!#]~1f!$$\/f!sh&Q14!s2&S4K!#^70f!#^7414fg!sS&LO2S4M!x?$L!#^D3g!#^D7h!sa&N!uN%4N!#^D3h!#^D4i!s[&O!#^G1i!#^G4j!sQ&Pfj!#^J-j!#^J-k!sJ&Q!}_'!v~$lO2Q1cfl!#^M%cQ16Q4CO2S4Rf!$2#&nO2S4SQ1cfo!$2b$4T!#^M'!$244!#[$$!#Z|+!#UbD!$D<$!tD%U!#PA'!#M_8Q4Rf0!#HD-i2W2H!#Md$Wi2X2H!#Mv$X!#HPMK!s+$L!s+$B!#HP@i2Y5heq_!sM%Yi2Z!s5$S!s5$Zi2[6heq_c'!s6$!#M3&nQ4CQ1oQ!|i$!z9$4DO2!|r,19f4f3O2O1S4V!{~+2Q4VO3S4WeQ4W!|O0GO2S4X!sO+4Q4XO3S4YeQ4Y!sO0!zh$Z!sO+6Q4ZO3S4[eQ4[Q1]fc!|x/c!|x2e!|x6g017<Q!#3p'!$u>$!#3G2\!s8&!so$4\!s1,!s<,1o!sk,:f9!sk4!vF&!~C>!sf,;f:O2S4]!si7Q!$lI'4C!#t5$4^O1!s9'!sh'<f;!u=6_!#3<%!x&&_!x&'14!s3,!#3;,!s;'Q4R!#3<-!t4,=f<!t46`!{^&!$p'%4a!uq0Q1tQ!sI&!sD$!u;$!#?$$!s4%!t-->f=!t-6b!t-&!xL$7Q4c!#4$2Q!sI&Q4^!#4%'!s{,?f>!s{6d!s8&!#4E-Q!s<'!sn,!tk-@f?!sn6e!sX&e!#4c,Q!s<'!sh2Af@!y=9!sO$jfn!#8C1o!#8C/o!#8C,!s2%S4f!#8C0o!#8C7p!sS&g!wH&g!#8@3p!#8@7q!s^&h!w>&h!#8@3q!#8@4r!s9&!#8=/r!#8=4!$s#$S4ifs!#8=-s!#8=-t!s3,!~@'u!u:$fu!#oa+nf9!vb&!w&$J!$CW$SQ1WO1S4jO2O2fh!sd&wO2S4kQ1cfx!#ox$E!#8Q&1!#\y'!#8Z2!#mO,2O2f!$Cz&3!$Z~$!#lnA!#9/?j!}x$U!$+t%kg017mQ1!$,;1sQ2_O3S4lQ4UO3!$Vt&!yT'!#ei'!#a7I!$0u$`!sr&k!t3&4l!#:^&jO2S4m!#fg/!#aCJ!va,!#8~&f0O2!{c,1f2!{c4!x1+1!x1/2f3O2!tZ$!#6=,!#^l1f0fNfOf>fKO4!t`$?i2\!$Ds%8!s7$\i2]3H1!#PF$]i2^3H1!#JV$^!#<F<i2_2r!#<L$_i2`2q!s2%`i2a3H1!$OC$ai2b3H1!s@%bi2c2H9!s2$ci2d2H!tL%d!s+$W!s+$!#=>-X!s+$!#=D:!#=>/!s+$\!s+$Y!s+$Z!s+$[!s+$F!$S3%9Q4B!vI&S4neQ4n!wK'2Q44Q47Q4!#Lm+!#G}&o!#SW%!}'$48f0!#K>6!#K9$!#K4$!sz&47!#K1-f0fa!tO$IQ4X!#>J15f4!#>J$pO!#Gs,pO3S4qeQ4q!#=y/HO2S4rO!#Gs,rO3S4seQ4s!sO0MO2S4t!sO+7Q4tO3S4ueQ4uQ1]!#H#%!~J&!~~$!#>J&4K!#H=@g!#6x1h!#6x/h!#6x&4N!#6n0h!#6n7!#Fs&!$SN%4!$SN4i!#6n44P!u0%4P!#6d3j!#6d4k!#6d6k!#6d4l!s9$fl!#6a-!s:%S4w!sJ&m!s6&x!yM'SQ1cfn!#Gt&!#9|$!wG%Y!#O`'UO2O2O2fa!w4&!xV$cfq!$#OP!$#R4B!$J56=O3S4yO3S4z!$J9&4{!sa&!s/~!s/@!$J9c!#9N,9O2S4|f9!$I},4}f9Q2N!$JS$M!$#{,3df3!sc'Lf9Q2JO4S4~!$JI^!#~NEVO2S50!#s|051!#9kIl!$$T/!#zz[!t>L!u%%@O2S52!$$Q1S53!#~Nv50!$$T/S54!$$W_!su&!$uh'55Q2g!$$Z~cQ50!t;+6!u2D!${@8<O6S57!xzE!t;08!$${t51O6S59!$$~Z50Q52O3S5:Q2lO3S5;!zwM!zUFTQ1YO1O2S5<!tH$!$tx4!t&]<Q2p!t&%=!t&$!$$Jh`!zK$!v@$5<Q5=O3S5>!t$hq!$'B05?!sud!$zQkl!#5B1@!yeMcQ4!}p'!$&=6!$&?li2e4__x!s@%e!s+$!$&MH10Q30Q!$&D'!#A%$8!$C<$35!s<%S5AQ1c!$v6$2S5B!#@8$f:f6!$%6$!sb'c!$&-%S5CQ12f>!$&n$;!#@P,3RQ!$uf'5D!#Ck'19Q1nf<f=O2S5E!$''0!sI$:f6O!$uX'f8!#i$$7!#X;$!s[$F!#D8'<!$'L&f=!$'>$!s<$=!#X}$5GQ1cf;Q5F!#D20!s+\!$'?T!$Hl$!$'E6fGfH!$'+$!#B6$ZO2S5H!s3&^O2ft!$';,@fAfKfiflfp!$Me5W!s+$!#aky!s+$!#KM/O!zt%F!#J|+`!#DW'g018PS5!$#D&!#{P'JfFO4S5JO3!#Dw&g018mS5K!sP&!sA%O!#qI&e!t'&1Ef`Q5J!#vU&5LeQ5L!{3'!#q1&42Q3m!xt%1f2O2S5M!yf'7f!$q[$!sO&5!sO$!zQ'NQ5M!s@'o!s@-g019J!#w=%!#M87i2f1y!w;$fi2g1x!s1$g!te&5N!x\$f!s+$gf0f4Q19Q4ZQ4r!#MB16f5O2O1S5O!zx+4Q5OO3S5PeS5QQ5P!#Lt/IO2S5R!sR+6Q5RO3S5SeS5TQ5S!sR0NO2S5UO2S5V!~E+5UO3S5WeS5XQ5WQ1]!#dU%S5Y!#IC%e!#MQ$4M!{_/S5Z!#ML2!#m%%5[!#MO+i!#MO+4OO2Q4!$p=,S5\Q1q!#M5&5]!#MN/!#Ln$cQ4P!#MD/S5^Q1t!#m3&5_!#MJ0Q!#MJ%Q!#MJ/S5`Q1w!#mC&5a!#M$+4w!#MI,S5bQ1x!#L}&5c!sM-xf!y6-dQ1o!#M;&5e!xM$4!#`9%S5f!zA'!vW$oO2S5gQ4T!s6$9Q!~$+VO2O2fBO2fb!sQ&qO2S5hQ1cfr!#nO$5i!#MMN!s%%!#MS1!%N^'!s%+9O1S5j!#u|%5kO2Q2@!sK$!%N$&5jO2S5lO3S5m!#Mr%!s}4!sX+:O3!$qu3!sC+;O3Q4y!#Lf&>O2S5n!sq&!s/+!ty55kO1O2Q!tK3!sa5!s/n!#Nyn;O2S5of;!$OH,;!#Nv'!sN%!s?%f5Q4|!$P,6!sE&4Q2J!$P,$!s=06!t6&:O2S5p!$;A$!#ONY!#NnQ!%E4&S5q!#FxD!#Mm[!#M@D55!#K7:=O6!#P]^!#LVZ>O6Q!#K~_!#KbKXQ2YQ!#KFj!#J2%`!#K6mT!#K6'r!#L:m!%Rs-<Q1U!t0%!t&i!#L4$=Q5r!#iv$!s}L!#Kbh!|b,t!t?D!#K8+!$M}8O!$N%rei2h5__x1!#fy$hi2i!s5$!$8{$i!s+$!#J~K!s%%3!#zF%f4f!#c0+35Q3<!#Bx&c!$p&$!#x^%f<f6O2f>!#J}1<!sF$f@!#Jz$=!#Jz,5G!#Jz'!#JT&!#Jw%>f?O2!#Jt5;f5!#Jt'=f7!s2+9f?!$$y%9!sb&@!#Jg-!#J}%!s@$!s<&>!#J}%uQ17Q5F!u+,!s+h!#K'Zh!s+$i!#K7;!#EK%IfH!#EK$vfHfIfuQ18f6fG!#@=%[!#ff'_O2!#KG1BfFfjfmfqOI!z'$!#KI~!#KIS3!#KI'Q!#KD4KfGO4S5w!#KD+Q!#K?+w!#K?'3m!#K?/3Q5w!s<&S5xeQ5xg019jp,2nZp,1Lfbf4fLfH!$u=$Q!#H~$!#HX$!#H/$5YQ!#Ga15[Q5\Q5]Q5^Q5_Q5`Q5aQ5bQ5cQ5dQ!#E:$!#E0'!#D~&fp!#Dn%5hQ!#DZP!#BY1CQ!#je+5y!#AM&!s/~!s/?!#Bjb4}f3!#BN1M!#jg-!#jX09Q!#jH_!#Ax,!$jiF!#AK}!#>$@0!$i>1g!#A]~Q!#frCn!#fr/!#Ao~!#Ao&!#fS,5:!$hHnsQ2YQ5=!#=]'z!#?ue3fQ5<O3S5{Q2k!t'/|!t'a`!w=${!#@oI!$ioD!$hCD!$gnK`!%_k/O8S5}!#@m~!#@m$!#@OP30Q!%[Y'5AQ!#d/,5!#d/-S5~Q!#d$,6!#d$-S60Q!#cw05Ef7O2S61!#?{16f;O3S62Q3l!#ck'!%2a$63!#?V';!#?l$3;Q3<Q3Q!t2'4!#?O~!#?O=!#?C7!#?5$!#?3%fu!%2//FfL!#>w%!#cB~!#cBGfD!t8$;!#ZX&9Q1N!$3C$Q4r!%%?&!$/|$!$j>4b!&38'6!$<>%J!$Vl&MO2!s1&6!$]u&!t0,P!t0&5R!t0Cc!t0,6!t02O!t0,!sA&!$XOIe!sz,!$^g%!w9$0!&<_'9!tV,QO!$6I%Q4I!tz:!sk%!tg-R!tg+!tA+f!$Yj-g01;R!tyIh!$ZJ6f9Q3\Q11f9!s]&!sZ19!uU,8!tX5g!sx/Q!%3p+4f9!$/o+!wq'8f9O2S69!v4'9f9!u{'!ut+8!ut%FO2S6:!uS%lQ4]O1Q3\Q69Q6:!$V=,]O1S6;O!}~'9Q6!~L$<eS6=Q6<Q!#er';!#er$6>eS6?Q6>!#fI/SO2S6!#KZ-6@O3S6AeS6BQ6Ag01=]!v76<!uq,S6C!sD3j!sD/DO2Q1cg01>DS6EQ6CO1S6FQ6EQ6DO1S6GO2S6Hg01>dg01?!z7%JQ6E!s\%?hQ6CQ6!$X`&6FO2Q6DQ6G!s7'GO2O<f3O4S6IQ!so$@JS6!u$4=!tb/KO1S6L!#gJ%6EQ6KO1O2S6MQ!s_5l!s_/NO1S6O!s_-N!s_%PQ1]!#fL&6Q!#ec%mO!$8:-f!#O/0S6R!#io2!$G8%6S!#io+qQ!$8@-!$FW$O2Q4h!#iv,6TQ1q!$G=&6U!$8F2!$Fd$S6V!wN$Q6V!#j$06WQ1t!sK+X!#j$0iO!#j$$i!#j$06YQ1w!$GR&6Z!$8R/t!{a,!sT'[Q1x!s>&S6\!$8X/u!s<$fu!sS,]Q1o!s=&S6^!sM&!$:J$S6_!~F&!$GT$w!#iY$6`!|o&JO2fj!wB&yO2S6aQ1cfz!sL&b!#LK_!$8N5!s/%!#hA$4O!&8O$!#Jx&>O2S6!%8'&!s/~!s/@!#h`c!#gT%!#Ly13L!#Ly>!#M]/|!%9z-!s\1O!$8g~<Q3M!}O%d!$&P06e!#DzI!%-J$l!#IWL!s=9!t>L!#d%&!u-'!%:D2S6g!tQZ!tF@6d!$8q06h!#P2_!su&!#P2h!vOA[Q2cQ6d!u/+i!#P_h!sx+!$8Pt6eO6S6j!y#Jl!$8P26dQ6fO3S6k!#Q1P!#P\D!#Oybl!#OyO!#SjFo!srkk!}z,!sr+!#O|~!#O|[!#>,$3!%[u,5AQ5~Q!#OS-8Q!#OI,!#O=':Q63O2Q3PQ17f9f<O2Q!#N|~!#N|T!#gA$QfPO2O1fPfQf}f6fOQ18!#O/,EfNfTfrfufy!#O/~!#O/6i2j5cst!$YW%ji2k4cst!&&g$ki2l5Hlen!sC%l!s+$!#O[/Q!#H<$!#H$$6BQ6AQ6IQ6HQ6LQ6MQ6OQ6PQ6QQ!#Cu16SQ6TQ6UQ6WQ6XQ6YQ6ZQ6[Q6\Q6]Q!#A/$!#@}-!#@s%!$b'$!#JW2!#F&'J!#KX/1FO2fjQ6aQ!#A3P!s%/!#A?05l!#A,&!%v0'BQ3b!#A+/l!#?g&!s/~!s/?!#A+cJf4Q5p!#fz-!s+%IQ10!%d|$!#@b,6Q5o!$&^0M!$&L+!s^-=O2!#A6-f7!#ABg!#?E,!$&-F!#?&[!#>Uh!#70+!$%98?!$&X_!#>@D!tE:@O6!#;#F!#>Xf!#><KX!#><+6kQ2l!#h9j!$'5$!$%,n2_!$m0/5sQ2sO3Q4m!|u%k!%xs6!#=c\!t2%>Q!$l|,!v-a<!$PU+2X!u1$S6m!t$J!$'Db!xM%m!&Q@%!%uuM!$'nO!x2GtQ2_!tR2!#AZ6!#A`{h!s+$ii2m5__x!$ow%mi2n!s5$!$p;$!%8q$!$+YQ!s%%3R!#jM&f7!$+_+<Q5u!s2&1c!$NU$!$+_&>f7!$'1$!sF+Q!&6w&2fBQ1cf8f?!#X_+!t+&?!$Qb%!$+i0;!$+i%@fA!%T-$!#kl1>!$+Q,8!#=x%@!%+,$!$xu$!%wc%!#><&?!$}E$!#dg%cf@!$,2$9!s6%!sy%!%UU1@f;O2!tM$!sr&!tZ$!sS&@!#c,%!sS'=f>O2!$-%&!#Dva!#E0l!$,W-m!s+$n!#EH<!#ca$cO2fPfQ!#A\4}!#A\+f}!%VK&!sM5O!sM,!s@$fO!#F-,DfGfMfRfrftfufyO!#E@$!#n;~!#n;4j!s+$k!s+$!#Ep5O4O4!%W>$i2o4Hle!|P%oi2p3Hw!%UZ$p!tm'11!td$1!$yk-q1a!sp$qi2r5Hdea!$y5$ri2s5Hlive!s5$si2t3Hl!s3%ti2u3Hg!s3%u!s+$0i2v1!%7,$vi2w1!uP%w!s+$!%YR$!uV%D!s2'0!s>$012D!vZ2!tk0x3Hov!sY$x!sk-x!s+'012xi2y3Hi!ul%y!u_+!sr4!sF$!tF%P!t@+!v,-12g!sL1Q!sL=i2z1!us%zO!%[Q%n0112Q01020101f0O!$}F$O!s+$Qi2{3Hn!vH%{i2|3Hc!s3%|i2}4Hc6!%#-$}i2~3Hw!yJ%~i303Hf!ut$30i313Hc!s3%1i322HwpB0132i333Hfl!s3$3!vi=!uO%i343Ha!sS%4!sSE51c!sQ$5o").
Qed.

  Lemma scan : forall k c, (length (List.filter (live_at c) L) <= k)%nat -> scan_inv c ->
    exists g, gap_at g.
  Proof.
    induction k as [|k IH]; intros c Hk Hinv.
    - destruct (scan_ok_or_step c Hinv) as [Hok|(c' & _ & Hlt)]; [|lia].
      exists c. exact Hok.
    - destruct (scan_ok_or_step c Hinv) as [Hok|(c' & Hinv' & Hlt)].
      + exists c. exact Hok.
      + apply (IH c'); [lia|exact Hinv'].
  Qed.

  Theorem free_gap_of_slack :
    bottomup_floor + nZ + gap_weight nZ L <= alloc_ceiling ->
    exists g, g mod page_size = 0 /\ bottomup_floor <= g /\ g + nZ <= alloc_ceiling
              /\ region_free L (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true.
  Proof.
    intros Hslack.
    assert (Hinv : scan_inv bottomup_floor).
    { split; [rewrite bottomup_floor_val; reflexivity|]. split; [lia|].
      pose proof (gap_weight_filter_le nZ (live_at bottomup_floor) L HnZ). lia. }
    exact (scan _ bottomup_floor (le_n _) Hinv).
  Qed.
End Gap.

Fixpoint gw_sizes (l : list (word * word)) : Z :=
  match l with [] => 0 | iv :: r => bv_unsigned (snd iv) + gw_sizes r end.

Lemma gap_weight_sizes : forall nZ l,
  gap_weight nZ l = gw_sizes l + Z.of_nat (length l) * (nZ + 4095).
Proof.
  intros nZ l. induction l as [|[b s] l IH]; cbn -[Z.of_nat Z.mul Z.add]; [reflexivity|].
  rewrite IH, Nat2Z.inj_succ. lia.
Qed.

(* the last conjunct `hint_placement_ok_b (Z_to_bv 64 0) h g nZ
   = true` is dropped. At placement_ok_b is Linux's top-down placement (lps727 Common/AsanCeil), so a free
   gap above bottomup_floor is no longer the kernel's answer, and hint_placement_ok_b_of_floor is gone. Proof: a
   script over free_gap_of_slack (the replayed one named the removed lemma). *)
Theorem free_gap_of_totals : forall (h : VmMaps) nZ tot,
  0 <= nZ ->
  gw_sizes (vm_reserved h ++ vm_maps h) <= tot ->
  bottomup_floor + nZ + tot + Z.of_nat (length (vm_reserved h ++ vm_maps h)) * (nZ + 4095) <= alloc_ceiling ->
  exists g, g mod page_size = 0 /\ bottomup_floor <= g /\ g + nZ <= alloc_ceiling
            /\ region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 g) (Z_to_bv 64 nZ) = true.
Proof.
  intros h nZ tot HnZ Htot Hband.
  assert (Hs : bottomup_floor + nZ + gap_weight nZ (vm_reserved h ++ vm_maps h) <= alloc_ceiling)
    by (rewrite gap_weight_sizes; lia).
  first [ destruct (free_gap_of_slack (vm_reserved h ++ vm_maps h) nZ HnZ Hs) as (g & G1 & G2 & G3 & G4)
        | destruct (free_gap_of_slack (vm_reserved h ++ vm_maps h) nZ Hs) as (g & G1 & G2 & G3 & G4) ].
  exists g. repeat split; assumption.
Qed.

Definition ledger_split (l : list (word * word)) (K Y : Z) : Prop :=
  forall b s, In (b, s) l -> bv_unsigned b + bv_unsigned s <= K \/ Y <= bv_unsigned b.

Lemma ledger_split_mono : forall l K Y Y',
  ledger_split l K Y -> Y' <= Y -> ledger_split l K Y'.
Proof. intros l K Y Y' H HY b s Hin. destruct (H b s Hin); [left|right]; lia. Qed.

Lemma ledger_split_cons : forall l K Y b s,
  ledger_split l K Y ->
  bv_unsigned b + bv_unsigned s <= K \/ Y <= bv_unsigned b ->
  ledger_split ((b, s) :: l) K Y.
Proof.
  intros l K Y b s H Hbs b' s' [Heq|Hin]; [injection Heq as <- <-; exact Hbs|].
  exact (H b' s' Hin).
Qed.

Lemma ledger_split_app : forall l1 l2 K Y,
  ledger_split l1 K Y -> ledger_split l2 K Y -> ledger_split (l1 ++ l2) K Y.
Proof.
  intros l1 l2 K Y H1 H2 b s Hin. apply in_app_iff in Hin as [Hin|Hin]; eauto.
Qed.

Lemma ledger_split_app_inv : forall l1 l2 K Y,
  ledger_split (l1 ++ l2) K Y -> ledger_split l1 K Y /\ ledger_split l2 K Y.
Proof.
  intros l1 l2 K Y H. split; intros b s Hin; apply H; apply in_app_iff; auto.
Qed.

Lemma ledger_split_incl : forall l l' K Y,
  ledger_split l K Y -> incl l' l -> ledger_split l' K Y.
Proof. intros l l' K Y H Hincl b s Hin. apply H. apply Hincl. exact Hin. Qed.

Lemma ledger_split_filter : forall f l K Y,
  ledger_split l K Y -> ledger_split (List.filter f l) K Y.
Proof.
  intros f l K Y H. apply (ledger_split_incl l); [exact H|].
  intros x Hx. apply filter_In in Hx. tauto.
Qed.

Definition kHighMemBeg : Z := 0x10007fff8000.

