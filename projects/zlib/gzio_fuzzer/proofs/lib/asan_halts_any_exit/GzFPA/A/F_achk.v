(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/BA/F_achk.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and addresses changed; 2 of its 82 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFP.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.Lib Require Import ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzFPA.A Require Import Layout Shadow R_m2s I_consts I_qck D_kit I_memcpyw I_memsetw I_strnlenw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_F_achk () := KReplay.lz_vm "##SXI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit5GzFPA1A6F_achk4ictx!t@25Logic3and!t9i9I_memcpyw6icells!s{msetw9!s{%_m!s~h:I_strnlen!t#+sn!t#g5R_m2s9m2s_!u{l5D_kit8agree_on!y-n5in_rl!swn3ICR!su_4GzFP3Lib5Frame5wmono!tne3Lib6ImageA5asegs!trh4Step8ro!xX%!#3?=Z!~rI1K!~r;4list02I!vxhCells4cell00K!sxs1C!#6a?7Z_to_bv!u`B1!tft4!x`ow!~:m6Shadow3SHB!#4,l;kHighMemEnd!zU@1I!sD?0I!wlA0C56Stdlib6ZArith6BinInt1Z2le!sB>t!sB<3add!sC<6of_natC!y1m:!#8H%ize!#7Nl>!~o'_agre!t#n9!#8O$sub!t{ow!t{/K!#>a;1C!sA13Nat3add!~#<3nat!#5M-!sE71C4!xZ&9micromega;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq_iff!u\82eq!{u/!s@20!t$B5mkrelC!se78iff_refl!tkCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!wd@!~=,5!}?$8PeanoNa!xj+!}`34Znat5Nat2Z7inj_addI!tU5:ZM!t`,!s^$!{$$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'!x\7!su%5eKind!#5n<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!~T=!v>%!t8J5!t8E3!t8<!#M\&2!vfF6!sJF3!y%<8B!sJ&!sH6!{R-CZ!sT$Checker_sou!y^?bool!#QB-!sF81!t@A=!t@0!sR6!|N&4f!{95!#5P%or!#>C3!s@%5False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition chkr (m : mem) (p n : Z) : Prop :=
  acc asegs m p n
  /\ (forall i, 0 <= i < n -> exists w : word, ro_cells asegs m (al8 (shad (p + i))) [C8 w])
  /\ (region_in_mem p n /\ n <= 2^40).

Lemma chkr_chk_ok : forall m p n, chkr m p n -> chk_ok m p n.
Proof.
  intros m p n (AC & QW & RO). split; [exact AC|]. split; [| intros _; exact RO].
  intros Hn. destruct (QW 0 ltac:(lia)) as (w1 & W1). destruct (QW (n - 1) ltac:(lia)) as (w2 & W2).
  exists w1, w2. rewrite Z.add_0_r in W1. replace (p + (n - 1)) with (p + n - 1) in W2 by lia. split; assumption.
Qed.

Lemma chkr_sub : forall m p n p' n', chkr m p n -> p <= p' -> p' + n' <= p + n -> 0 <= n' -> chkr m p' n'.
Proof.
  intros m p n p' n' (AC & QW & RO) H1 H2 H3. split; [| split].
  - intros i Hi. replace (p' + i) with (p + (p' - p + i)) by lia. apply AC. lia.
  - intros i Hi. replace (p' + i) with (p + (p' - p + i)) by lia. apply QW. lia.
  - destruct RO as (RIM & Hb). split; [| lia].
    unfold region_in_mem in *. lia.
Qed.

Lemma chkr_bound : forall m p n, chkr m p n -> 0 <= p /\ p + n + 8 <= kHighMemEnd.
Proof. intros m p n (_ & _ & (RIM & _)). unfold region_in_mem, kLowMemEnd, kHighShadowEnd, kHighMemEnd in *. lia. Qed.

Definition SHADOW_LO : Z := 0x7fff8000.
Definition SHADOW_HI : Z := 0x10007fff8007.

Lemma chkr_agree : forall m m' p n, chkr m p n ->
  agree_on (fun x => SHADOW_LO <= x < SHADOW_HI) m m' -> chkr m' p n.
Proof.
  intros m m' p n C AG. pose proof (chkr_bound m p n C) as (H0 & H1). unfold kHighMemEnd in H1.
  destruct C as (AC & QW & RO). split; [| split; [| exact RO]].
  - intros i Hi. destruct (AC i Hi) as (b & Hb & Ok). exists b. split; [| exact Ok].
    apply (bytes_at_agree asegs m m' _ _ Hb). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [length] in Hx.
    unfold SHADOW_LO, SHADOW_HI, shad, SHB in *. Z.div_mod_to_equations. lia.
  - intros i Hi. destruct (QW i Hi) as (w & Hw). exists w.
    apply (ro_cells_agree asegs m m' _ _ Hw). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [cells_size csize] in Hx.
    unfold SHADOW_LO, SHADOW_HI, al8, shad, SHB in *. Z.div_mod_to_equations. lia.
Qed.

Lemma chkr_munch : forall W m m' p n, chkr m p n -> munch W m m' ->
  (forall x, SHADOW_LO <= x < SHADOW_HI -> outside W x) -> chkr m' p n.
Proof.
  intros W m m' p n C MU HW. apply (chkr_agree m m' p n C). apply (agree_of_munch W m m' _ MU). exact HW.
Qed.

Definition ictx (m : mem) : Prop := icells m /\ icells_ms m /\ icells_sn m /\ m2s_cells m.

Fixpoint in_rl (l : list (Z * Z)) (x : Z) : Prop :=
  match l with [] => False | (lo, hi) :: l' => (lo <= x < hi) \/ in_rl l' x end.
Definition ICR : list (Z * Z) :=
  [(0xc6140, 0xc6170); (0xc6cb8, 0xc6cc0); (0xc7e80, 0xc7e88); (0xc7f70, 0xc7f78); (0xc7fc0, 0xc7fd0);
   (0xcf478, 0xcf480); (0xd0158, 0xd0178); (0x1610a3, 0x1610a4)].

Lemma ictx_agree : forall m m', ictx m -> agree_on (in_rl ICR) m m' -> wmono asegs m m' -> ictx m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_F_achk ()) [] "#%d<p%1p%2p%3p%4p%5p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/%O1S15O1g002;Q10Q11Q14O1S16O1O1pB1!t'$7Q17g002]S18f1!sU$3mS19g004HS1:f2O1Q!s5$5]S1;!s5,75S1<f2!sX$8NS1=f2O1O2O2g009bS1>g00;5S1?g00<FS1@O1f3f2O3g00=US1Ag00>fS1Bf4f3O3Q18f4!te'!s+%f0Q1:f4!t?'@9S1CQ1Bf5g00ALS1D!u{2AjS1E!s4$!s+/!s%+E!s81EQ!vP%S1FO1S1G!vQ'HO1S1I!va'!s:%JO1S1K!s:1Lg00BOS1Mg00BoS1Ng00DAS1Og00ESS1PQ15Q!tr0E!s%-!s;/!sA2!tX$S1Q!t=1R!s5/!s;'SO2O1S1Tg00F9S1UQ1NO1O3S1VO4Q19Q!vN&!tU:!vA/!s8%!um-S1W!t>5XQ1MQ1NQ1OQ!uV,!sj2!wE;!tN/F!t%3!t/'Y!s3/Z!s,%[O!z2$!uS,\!uS>!u\5!s%/H!t',]O1S1^!s4'_O1S1`!tK/a!ua7!t/2!vk2!tG;2Q!}R,b!t0,cO1S1d!s2%e!tI,!s$-!un2f!un2S!tqC!s%DE!s%O3!tr8!s$M!uD2gO4!uA,[!uA%g00FY!uC$6!uC$3!s]5hO4O2O2O2!v%$;f6!~}$Q1<!s0%=f6!#44$Q1>Q1?Q1@O1f7f6O3Q1AQ1Bf8f7!#3s$8!#3s0!#3y+!tb$7Q1LQ!|U18Q1XQ!z;18Q1aQ!w^18!w^$!uS,8!uS$!u+1!s?$9!su59!su59!su29!su/!uy&:!uy+!s0$=f:!uy5;f:!uy+<f;!uy%<!uy@;!to5<!to5<!to2<!to4!s=$=!s`5=!s`2=!s`,!uO&>!uO+!s0$=f>!uO5?f>!uO+@f?!uO%@!uO@?!tZ5@!tZ2@!tZ2!s;$A!sK2A!sK'!t}&B!t}+!s0$=fB!t}5CfB!t}+DfC!t}%D!t}@C!tE2D!tE2E!tE+!s0$=fE!tE'!sE$F!sE+!s0$=fFO1!tb1GfF!tb+HfG!tb%H!#<z4;fH!sr&!tV$I!|15I!yI5I!#9s3!#6e/i!#4r<E!#4`<d!#3kJj!tY2!vg0I!}Q6<fJ!vD%J!vD3KfJ!vD+LfK!vD%L!x$@K!v@5L!v@5LQ1iQ!tx1L!tx2L!#3K:M!su5M!su5M!su2M!}Z4<fN!um%N!um3OfN!um+PfO!um%P!um@O!tc5P!tc5P!tc2P!#3?8Q!s`5Q!s`2Q!}c2<fR!uC%R!uC3SfR!uC+TfS!uC%T!uC@S!tN5T!tN2T!#336U!sK2U!}l0<fV!tq%V!tq3WfV!tq+XfW!tq%X!tq@W!t92X!t92Y!t9%Y!t9%!s9$Z!s9%!s,$!tJ,[fZ!tJ+\f[!tJ%\!~g5<f\!~g/]!#?_6!#GT1k!#@:?!#De1!s%/!s}2!#Av,lO1!s$>!~g$!tAA!t25!s5/Q!t,@!#3p1O3S1m!y:/]!~Y5]!#B~<!tC%]!t+,S1n!s3/o!#5|BE!u51!#D}Gp!tkA!v</^!tY,q!tf/r!tf@E!uX4!s++c!to8!s$%!tu2s!tu2!{Q'9g00GkS1t!u50!#JR%u!{f&!uR-!t_>!s;/!yl8S1v!s1,w!#70,!#4Z$=f^!|W1_f^!|W+`f_!|W%`!}{@_Q1kQ!yZ1`!yZ5`Q1oQ!x$1`Q1rQ!vD1`!vD-Q!v?%`Q!v21`Q!u>6!sf'a!tG5a!tG5a!tG5a!tG5a!tG2a!tG3Q1=fb!v]1cfb!v]+dfc!v]%d!v]@c!u%5d!u%5d!u%5d!u%5d!u%2d!u%5!sd'e!t25e!t25e!t25e!t22e!t21Q1=ff!v31gff!v3+hfg!v3%h!v3@g!tl5h!tl5h!tl5h!tl2h!tl3!sb'i!su5i!su5i!su2i!su/Q1=fj!ua1kfj!ua+lfk!ua%l!ua@k!tW5l!tW5l!tW2l!tW1!s`'m!s`5m!s`2m!s`,Q1=fn!u71ofn!u7+pfo!u7%p!u7@o!tB5p!tB2p!tB/!sK'q!sK2q!sK'Q1=fr!te1sfr!te+tfs!te%t!te;!t,$s!t,2t!t,/u!#>D%!sP$v!}8$!#8]$T!#>+HYO1S1xO1S1yO!#8N1!#YrC!s]$z!s]Q!t4-S1{!#=X2!#=\$|!wH/v!w[$!s{0g00I>!#:B2}O4!sX,{!sX5JM!tm6g00KcS1~O2O1S20!sD&20!tb1S21!x_%!x5,wfv!x5+xfw!x5%x!#C,4!t_$x!w]$!uL0y!uL$!u&,yQ1{Q!t5'!sK'z!sK2z!sK'!tX/{fz!tX+|f{!tX%|!tX:|!sx2}!sx7~f}!sx'p+01@f~O3g00LAS22g00L_S23!v<$!zN%p+01Cf1f0O4S24Q22!#>V$M?S25f3f0O2g00M[S26f0g00N7S27f3g00NTS28g0!s^$9f2!yX&!~d$?Q1@f1O2S2:!u8%i201xpB1120S2;g00PJ!tI&Ep+01Df3f2f1g00QcS2<!uA'!t[%Q25f4f0O2Q26f0Q27f4Q28Q29f3!tB,pB0!t&$=!sz-5f0O6O7i212HX!sG$1i221H!s1$2i232cs!s2$3i241A!s1$!uw$!v>'24Q2;!vD,!tt$O4!~I2123!s+$!s`0!we$!sZ%!vx&>Q!un$S7!s?&F!tw$!un%Q!ui/=!sD-6f0O6f5O8!u4%!u/%!u%%!t|6>!t|$!tH'E!t|Ag00TPS2?Q1:p+01!#Yo&;!s3/<!s3+=!s0&O2S2@O2Q2?!v5,B!#>v&S2A!#8O'!s?&!#Q{$S2B!s?3!#\+$S2C!s?3!#7h$S2D!s<0!#NK$S2EO2S2FO2S2GO2f1!tH%fN!y?+Q1Lf0O2S2H!yC'Q1LQ!ze$TkS2Ig00UBS2JQ!s%7g00UaS2!#N5/O1O1S2LQ2KO2S2MO1S2NO2S2OO!#q]$V@S2P!tJ,!v?$QQ26f1Q2OO2S2R!~p%!s;+!t_%7Q1D!#sQ$2SQ1~O2S2TO2S2UO2O2S2Vg00VgS2W!s^$R!sd32f0!{V%Q2TO1S2XO2S2Y!t^$WPS2Z!sV$Qg00X6S2[p-0Q2Q!sD$XPS2\!s6%Q2QO3eO3S2]g00XjS2^!yc$2Q26!t006!s=%g00YO!tT$f0O2O1i251y!sJ$5!}2'_f1f1Q2[Q22!v#%`Q2OQ2Yg00YmS2a!t-'!s%/7!t:0!s197!sS'[!tV%ZS!ta+[6Q27!ta&4O2i261m!s]$6i271n!s1$7S2b!y?$L!sh%Q1LO2S2cQ2NQ2Xg00[ZS2dg00\?S2e!tj-8!s%$!tb9e!sr&28f0O1!#4-+fQ2MQ2TQ2a!sJ$!s%%2!t~+\^S2g!t$'8Q27g00]>S2hQ2LQ2S!s{'SO2S2iQ2KQ1~!u''!y;$jOBS2kO<S2lOBO<O6f0O4Q2V!xB$2Q1Ug00]aS2mO1Q23Q2mO1g00^M!wY+ng00^kS2oQ2!#yn$_IS2pg00_mS2q!s;'`XS2rg00a7S2sQ2sg00aWS2tg00b7S2uQ!sQ&Q2rQ!sG$Q!sB%[S2v!sB:c?S2w!u{%cjS2x!wO,yg00dMS2zg00e!#9w$3O2S2{O4g00eWS2|O7S2}Q!t&9Q!s}$Q2{g00f7S2~g00f^S3!v/$2yQ!s/&x!vw+31!s4&!vq$32O3S33O3O4Q2|O7O7g00gAS34Q2s!v'$gcS35!tH9!v#8!tvB!tI%kO2S36Q2zQ2{!tH&S37!uYCQ2~!sg'!#Vi7J!#4g138O2!uN+Q!u<uXO2S39!u<2:!u<]!uB+!#|#43;!uA-S3<!uDvoO2S3=!uD2>!uDZEQ!#\n/3?!u50@!u5vrO2S3A!u52B!u5]!#]=-3C!u50D!u5vaO2S3E!u52F!{x`_!yX1G!u:0H!u:vSO2S3I!u:2J!{vc!uC%!$-<63K!uI0L!uIvuO2S3M!uI2N!yl]!#P~,S3O!u50Pg00hGS3Q!t%7f3O6S3RO7!s$/S3SO8g00hk!sY,tO2S3Tg00iMf0f2Q2[g00j?S3Ug00j_S3VO2Q2\Q!s6$k?f0f2O2Q3VO3dg00kk!u'$~f1O3O4S3Wi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#Hy$;i2<4__p!s4%<!#=;&9Q!#Eu'U!#Du%lJS3X!#Du&kf1O2S3Y!#Cz$38O!to$!sE+X!sE%Z!sE&;O2O2S3[!sH-o!sH%\!sH&?!sH%]!sH-r!sH%^!sH&C!sH%_!sH-a!sH%`!sH&G!sH%a!sH-S!sH%b!sH&K!sH%c!sH-u!sH%d!sH&O!sH%ef!#d^'!s$%S3f!#Kf,;!s+$<f0!so-wf3!#Oe$3!#j=0!#gy+3g!vh'dS3hO2S3if3f1O3S3ji2=7__arith!wk$=i2>3Hx0!s3$>Q2:ei2?2Hx!wl$?!#Cs'!wo0!#Jf%Q29Q1V!tB$!#RI$!#R?&!#R:$eO4S3kQ2?Q2BQ2Gf1!#Lp$fb!su'!x,$0O2S3l!t#,XQ2NO2S3m!sx%PQ19Q!xM+mO2S3n!#Jc$!s;'!s[&TO2S3o!v`%pQ2WQ3ZQ3n!sL3XO2S3qO2Q2Z!sG$ZQ!#J1$3Z!{n$!s1%Q3ZO3eO3Q!#I|=!#IU%`Q3mQ3qQ!#IF_b!v7$X!#FZ&XO2!#H\$Q!#FV/3pp-0!#FY'Q!#FT-Q2nQ!#FC%Q2p!#5KN!#@-H!#Dd$39Q!#DI/Q!#DD%!#6f:3R!s@<!#@?;!#>J<!#<U<!#:[<!#8R<3PQ!#6X94O6S3r!#6X2sO8Q3TQ3W!#5P$!#5D$!#5;$!#53$!#5'$i2@4__p!#Lo$@!wv-9Q!{J'!zb%Q3Xf2Q3XQ!#4Y$!#4=$!#3y$!#3]$!#3A$3ef3!~}3t!~}5!s+$@f0Q3i!#65+!#3''!#62$S3u!~b$4S3v!~W%!~P,!~J6!}I2!~J%\!~JAw!~J$CQ2Ff1!#W{$fr!~J-a!~J%x!t#,a!~J&y!~J/!#6c&yO2S3z!~J&`!}|,a!~J&{!uL%|!~J$`Q3z!sL3!~J$}!~J&`!sD$!~J%`!~J,`Q3`!~JNyQ3}!~Jda!tl$!~J%a!~J:|!~JwF!~JNE!~J;!{pJ!{h7!xh&!x$%Q!{/=Q!z`I!y_1!z`%f!z`?!z]$DQ2Ef1!#_A$fB!z]-S!z]%~!s|,S!z]%40!z]/!#=x%40O2S4!$/#%!s;'!s[&TO2S4!}d%43!z]$bQ41!sL3XO2S44!z]&b!sD$!z]%b!z],bQ3b!z]M40Q44!z]dS!tl$!z]%S!z]943!z]wJ!z]NI!z]v!xh&!x$%!z]]S45!sx2!x_&!z`%g!#6B?46f1!#f_$fY!zZ-[!zZ$47!sv,[!sv$IQ2JQ2KO1!#ei$48O1S49O2S4:!zr-!sh%1O2S4;!z|&:O2S4<!z|%!s;'!s}&!#ed$3O1!#[Y$4=O2S4>!{4%?Q2WQ4;Q4<!s\3!y],4=O1S4@O2S4A!{D%4;!sT$!{D$4;!{D+!s=$!{DN:Q4A!{Dd[!t|$!{D%[O2Q49Q4@Q2dQ!#csKfQ48Q4=!#c[7Q!#cV0Q2h!wg+!vs'!tJ&!$P[&!#c]&jOBO<S4B!|t/?!|tv!#RDF[O2S4C!#RD/!}QM4C!#bC/!u_,32O3S4D!}lr!{z'!z`%!#9Kc!|q59Q1hO1O1S4E!}l;O4S4FO4O4!#9Y$!#s=+2@Q2?Q!#rg$!#rT4!$CM$S4GQ2FO2S4HO2Q!#MF'4HQ!#B-$!sE$f1!sU%f^Q!~s,i!~s%I!u$,i!#:O%J!~[2i!~[%K!~[&JO2S4L!~[&K!}},i!#:Y%M!~K%N!~K$KQ4L!sL3XO2S4O!~;&K!sD$!~;%K!~;,KQ4K!~;NJQ4O!~;di!tl$!|o%i!#:Y9N!|c~!|c?iO2S4P!|c[P!#;6t!yO'!x]%!|He!zF1!|H%j!#Bm?!|C0!#|M4!#|F2!$?u+!#|I4!$9M$S4Q!s?3!$7'$S4R!s^$DQ!$,f&!sE&!$3R$S4S!s[0!$3X$S4!{t$UO2S4VO2S4WO2S4X!#|Y$kQ1mfRQ!}D,k!}D%Y!u|,k!#=9&LQ2MO2S4ZO1S4[O2S4\!#E$-!#]q%4\O2S4]!#E$%Y!}#,k!{E$!#E-&^O2S4_!}X%`Q2WQ3YQ4]!sW3!#<},^O1S4aO2S4b!#EC%Y!sT$!#EC$Y!#EC+YQ3Y!}hN\Q4b!}hdk!t|$!}h%kO2Q4[Q4a!#<}RZQ4^!#<}K!#yP$i!#z8&kOBS4cO<!#3%-`!#FYs!~IN36!s/'1!~R$S4d!~W8S!~WJ!~N,!zY&!yS%Q!#bE6Q3j!~HG!{J49Q1m!#N7CAQ4X!#:~%4QQ4Wf1!}m%fJQ!|T,o!|T%e!t0,o!#:r%f!|A/!#fK%4fO2S4g!|A&\!{h,o!|;&h!|6%i!|6$\Q4g!sL3XO2S4j!{~&\!sD$!{~%\!{~,\Q3\!{~NfQ4j!{~do!tl$!{~%o!#:h9i!#NCv>!zhN=!#:3u!xh&!x$%!#:3d!y_1!zi%p!ziC4RQ4Vf1!#93$fF!z]-r!z]%k!s|,r!z]&l!z]/!#m`%4lO2S4m!z]&^!z7,r!z]&n!z]%o!z]$^Q4m!sL3!z]$p!z]&^!sD$!z]%^!z],^Q3^!z]NlQ4p!z]dr!tl$!z]%r!z]:o!z]wB!z]NA!z]v!xh&!x$%!z]e!y_1!z]%s!#]YE4UQ46!zi$SQ4Tf0!#@W$f>!zi-u!zi%q!t0,uQ!#Uq$r!zi/!#t=%4rO2S4s!zi&d!zC,uQ!#UW$t!zi%u!zi$dQ4s!sL3@O2S4v!zi&d!sD$!zi%d!zi,dQ3d!ziNrQ4v!ziduQ1u!zi'u!#UG'!#So0u!ziwN!ziNMQ!#Rwt!xh&!x$%!zie!y_1!#Rj;f1!#Ge$f=!zJ-w!zJ%w!si,w!zJ&xO!#Q`0w!#Q`$y!zT&xO2S4!#lr%!s;'!se&!zT$!#lr$4|Q2WQ4yQ4z!sL3!zT$!#lr%4y!sD$!#Q`$y!zT+!s=$!zTNxQ4!#lrdwQ1w!zT'w!zT:|!#Q`~!#Q`=wO2S4~!$-c050!#QcM~!{4;!#xv~!#xv|!$2dO!vGI!w0%3g!$?7/!#yk1O7!~Z]!|x&!|-%!#ybK!$,:%!|Q'!$+t$!#yw2O2!#3O:f0Q3hQ!#y]&!#3ZF!~o1!#_F=!s$,Q2?!#To/!$\:1!$RV+}O4S51!s<0!$Z|$S52O2f0!sa%f9!tZ&!$-Z4!#Tg$!s+$4ZO2S53O2S54O1S55O2S56!#4i-!$Pa%56O2S57!$Q\92S!s+&4^O2S58O2S59O2S5:O2O2S5;Q!$QZ$57!$QZ<59O1S5<O2S5=O2Q2]!#4cG56Q5=!#4cc!$O\$cQ55Q5<!#TSQ54Q59!#TSS53Q58!s\T!#Ug$4cOBS5>OB!#U3/5;!#6Qs}!#5qL!$MX'31!s/,4dO3S5?O3!#U>h!{0'!yl%!#U>]!$7U7|!#EtB51Q5!|m$SQ1}f5Q!#ud@}!su?f0!}j%f!$dw%Q25Q1{f0O2S5@!ss,{Q28Q53O1S5AO2S5BO!#?:0{f1O2S5C!}Y&BO2S5D!}Y%!s;'!sm%!}H%E!}C%FQ2WQ5CQ5D!sL2!}C/8O1S5GO2S5H!#?J$5C!sT$[p-0Q5C!#?J'!s=$!#?JL5BQ5H!}ed{!t|$!#?J${O2Q5AQ5G!}mS!}7$5>!|R1F!#@$~!#@$={O2S5I!#jbY5IQ!|s$!#H3n!zE'!yK%!#H3c!{<429Q21!|1?!#;_,18!#jV%ei2A2R!uC%Ai2B2RO!s2$Bi2C2WM!t@$Ci2D2AG!s2$Di2E2X!$iz$Ei2F2X!$9v$F!$aA$n21110!s#$12!s/&!sF$2i2G2X!$H]$G!sREH2N7!s2$Hi2I2N6!s2$I!s^EJ2N!$dC$J!sREK2N4!s2$K!sREL2N!uj%L!sREM2N!v2%M!sREN2N!v2%N!sRC!sF'00!sr;O2M!ur%Oi2P2M!uR%P!tREQ2M!uR%Q!sRER2M!uR%R!sRES2M!uR%S!uReT2RI!s2$Ti2U3SHC!s3$U!tSEV2R!{'%V!sREW2G!u#%W!sREX2G!v#%X!uSeY2m'!s2$Y!s+$6o").
Qed.

Lemma ictx_munch : forall W m m', ictx m -> munch W m m' -> wmono asegs m m' ->
  (forall x, in_rl ICR x -> outside W x) -> ictx m'.
Proof.
  intros W m m' C MU WM HW. apply (ictx_agree m m' C); [| exact WM]. apply (agree_of_munch W m m' _ MU). exact HW.
Qed.

Definition PFX_A : Z := 0x10b6c.
Definition XDIG_A : Z := 0x26780.
Definition NULLS_A : Z := 0x207d2.
Definition rod_chk (m : mem) : Prop := chkr m PFX_A 10 /\ chkr m XDIG_A 16 /\ chkr m NULLS_A 7.
