(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require IcptSnB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessCase11W.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessCase11Pre () := KReplay.lz_vm "##;kI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4GzBH>HarnessCase11W7FMT_D_A!tR<3add!tSo2Gz6GzDe!si$enK!vX?2!sD=8positive03!sKG!sp-!wJ$5Logic2ex01I!s@;0!s@83and00C4!vM&5Lists4List2In!xX=prod00K!sFA1!w/o1B8RT_iface8ACC_LITS!vIG1K!um<!sA92or02!vd:q!uj?!{d$2!sFB!tB=!s@:eq01I!we'9micromega:ZM!s1';!{I%!v~$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'!zP,!su35eKind!zX=uni!t\?4ki!xh%!t|D4K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!#3J-!v=81!sF<6option!tZ8!v?35!wj<8B!sJ&!sH6!zw-CZ!sT$Checker_sou!xG?bool!}5?!sF$1!t@A=!t@0C!{7<4find!#7r?1".
Local Open Scope Z_scope.

(** A static format inside formats[4][4] lies in its ACC_LITS row. *)
Lemma c11_lits : forall (Fm : Z) (fmt : list Z), FMT_D_A <= Fm -> Fm + zlen fmt + 1 <= FMT_D_A + 16 ->
  exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase11Pre ()) [] "#$8\p%1p%2p%3p%4p'2g0000S10g000NS11Q10O1g000nS12g001JS13f1O2Q!s5$32S14Q14f!s3$OS15Q10f1O2O2g004jS16g005HS17O!s[$4Q13Q!s;%mS18Q!s%,7O1O1S19O1S1:O1S1;O1S1<!sq&6RS1=Q10Q!ti$6l!s1+7FS1>g007aS1?g0088!sA%O2S1@g008XS1A!s9%f1f0O4g0098S1BO3Q1>Q12f1f5!uE$!tk$4f5Q!u;%4O2O2Q16Q!u1+!sf$2!s$%i201kpB0120O2i211L!s3$1!sW$!uM/8g00:XS1CQ1C!s@2!s8$!u\$DO1S1EO1S1FO1!u~%G!s/%!s$,S1HQ!uy'!u0$?Q1@Q!uR'Q1Hf0O4Q!uN,Q1Hf4!uO/4!uO&3O2S1I!uR2!sf%!uS&!uN%Q1<g00;=!t85Q1<O4S1J!t<$S1K!t?,3!t?/3!t?&2!vh4!sj&2S1LO2O2S1Mg00;XS1Ng00<2S1O!t@16!vX7C!s/1!sA/!y[$PO1S1QO1S1RO1S1SO1S1TO1S1UO1S1V!v~3O1S1W!t9'!s|+!zT&XO1S1Y!s2%ZO4Q1JO3!v6'Jg00<LS1[!u&C!s~+!tJ8\!sY$!tD%!t=$]!s>%^O4S1_Q!t,EC!s+-!s/%!ui$`O1S1a!t4'b!tE3c!sq$!v@$dO4S1e!t84c!tg'CQ!}O%fO1S1gO1O4S1h!tgI!wu/!{I$S1iO1S1jO!u~4k!u~-!s++!wM&lO1S1mO1S1n!sU$4S1oQ!w?H!un2!sL$!y<$pO4S1qQ!x+K!s22gO1S1rO1S1sO1S1tO1S1u!tz%v!t@3!|B$w!vNIv!t}6YO1S1xO4S1y!t}I!sq%uO1S1zO1S1{!s{67!vd%|!teI!sh4!t]$}!v\L!tU$~!tU6mO1S20O4S21!tXI~!tX722!v7L!sl%tO1O1S23!ss1O!#7l'!}9%24O4S25!u\K23O1S26!sx2!uT%7!uTH!sc4!~c$28!sc4k!tS:;!u-%9O1S2:O1S2;O1S2<O1S2=!x_$2>!}nO!s%+E!tf1!tp/!se'2=O1S2?!s=$4S2@!t6L!s/%a!t+;2<!sw%A!u/U`!sz7!s|&;!s|%B!s|I!s/5RO1S2C!t/9O!#>L1TO1S2D!sB&4S2E!|FL!#;1,!t;%S2F!t>E!uw+!#6<$2GO1S2HO1S2I!sU%S2JO4S2K!wjQ!tID!sO$!t<%LO1S2M!t<'NO4S2O!}ZO!tQ2QO1S2P!ss%!s2$!wE$S!t\6!uP%T!xELCQ!sm8!uK0PO1S2UO1S2!#=W$4S2W!yNQ2RO!u2$X!t77!t%%YO4S2Z!wXK!sp6!w+%[!w+RCQ2Q!sq3!sw'!vi$\!swT!yJ,fO1S2!#6J%^O1S2_O1S2!}M6Q1pO4S2a!~BN!sm96Q!wj$4S2b!|sL!u|%!ti$c!sz91CQ!#D3%2dO4S2e!v2LCQ2cO1S2f!s};m!s5$4S2g!t~K!sr6!#:G$h!|oXrO1S2iO1S2jO1S2kO1S2l!t|;8Q1lO1S2!u+$S2nO4S2o!u/Ll!u/:p!vmO!to$q!sp5!|N$r!tZL!sh516Q2M!wR%s!vhOCQ!vX%tO1S2u!s}5!yH$v!~7L!sh5!w,%w!#5%N!tZ$x!tZ56Q1n!uY%y!t_L!sm82P!sm%z!|tO!tj%!z&${O1S2|!t$3!#6w'2LO!yw$}O4S2~!y5O|O1S30!s}5ZO4S31!t|K!sh6!tZ$3!#E?Q!u^$33O1S34!tb:!#E5K!sh76Q2IO1S36O4S37!vFN!tb%8!sx5^O4S39!tbL!sh52dO4S3:!tZN!s%&sO1S3;O1S3<!s{3!ua&?!z2$3=!t&Q!#BX'!sw5:!sw%>!xCO8Q!ts%?O1S3@!s}7!tH%2HO1S3AO1O1S3BO4S3C!}%K!s}6!sh%D!||LCQ3?!sk3!uk&9O1S3EO4S3F!#3YK8Q!w[8!sm%G!uNK!s2&UO1S3H!su7!{,$I!#5?M3!w'$J!sp4!|i%!#F^K!sh6!~M%L!y0LGO1S3M!tU36Q2m!yz%N!tZH!sh424O4S3!#Ga'J!xoL8Q1iO!z:$P!tc6GO1O4!t`I!se61!#Jy'3Q!smH!s%%!#[:3Q!se8!#_r$DO1S3R!sE6\!u7$]!u78!#]H&2U!t/$4!{FN!s%%2^O1S3SO1S3TO1S3U!u%416Q3AO1S3V!t,KCQ!sm6!uQ8!~'>T!sh3O1Q!tQJ!sp-!uP%W!sr62d!t^Q!sj71ZO4g00<lS3XQ1@O1O3!s$7S3YO3S3ZO3S3[O3S3\O3S3]O3S3^O3S3_O3S3`O3S3aO3S3bO3S3cO3S3dO3S3eO3S3fO3S3gO3S3hO3S3iO3S3jO3S3kO3S3lO3S3mO3S3nO3S3oO3S3pO3S3qO3S3rO3S3sO3S3tO3S3uO3S3vO3S3wO3S3xO3S3yO3S3zO3S3{O3S3|O3S3}O3S3~O3S40O3S41O3S42O3S43O3S44O3S45O3S46O3S47O3S48O3S49O3S4:O3S4;O3S4<O3S4=O3S4>O3S4?O3S4@O3S4AO3S4BO3S4CO3O3Q1NQ!#j&%_!#hB0Q4C!sE0e!sE3B!sE0h!sE3A!sE0o!sE3@!sE0q!sE3?!sE0w!sE3>!sE0y!sE3=!sE0|!sE3<!sE0}!sE3;!sE/21!sE3:!sE02!sE39!sE05!sE38!sE07!sE37!sE08!sE36!sE0>!sE35!sE0@!sE34!sE0A!sE3!x}02B!sE32!sE0E!sE31!sE0K!sE30!sE0O!sE23~!sE0T!sE3}!sE0W!sE3|!sE0Z!sE3{!sE0[!sE3z!sE0\!sE3y!sE0a!sE3x!sE0b!sE3w!sE0!|S33v!sE0g!sE3u!sE0!|r33t!sE0!|r33s!sE0p!sE3r!sE0r!sE3q!sE0s!sE3p!sE0v!sE3o!sE0!}w33n!sE0!}w33m!sE0z!sE3l!sE0~!sE3k!sE/3!}w33j!sE0!}w33i!sE0!}w33h!sE0!}w33g!sE09!sE3f!sE0:!sE3e!sE0=!sE3d!sE0!~]33c!sE0C!sE3b!sE0D!sE3a!sE0F!sE3`!sE0G!sE3_!sE0I!sE3^!sE0!~|33]!sE0L!sE3\!sE0N!sE3[!sE0!#3b3ZO3g00=L!sG&1J!sG3Y!sG%fS4D!s9%O2!#?88!s$~!s$$Q1Ke!#AJ%3Xg00>@S4EO1Q11Q4EO1g00>l!$,k$?J!$%-%f1g00?hQ10O1O4g00@F!$/x&@dS4Fg00AHS4G!s;'B3S4Hg00BRS4IQ4Ig00C2S4Jg00CRS4KQ!sQ&Q4HQ!sG$Q!sB$D6S4L!tI%DaS4MQ10Q!s+$g00EDS4N!u,$7O2S4OQ!s4&!$$k%2!v|$EgS4P!#Cs&!s=,FJS4Q!sp%Q!sF&HO2S4R!s4'<!wR$4g00G1S4SO7S4Tg00GQS4UQ4IO1Q4F!u&7Q!uA9Q!u<$Q4RQ4QQ4OO4Q!sz%VQ!su&g00H3!s`9VQ4TO7O8O8g00HW!sK,JO2g00I9f0f2Q4Dg00IkS4Wg00JKS4XO2Q1OQ!s6%kf!w|$Q4XO3dg00KW!vb%L6f1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!$0+$6!#H'&!$/S&0!$5k$!$/K+L!$/q%H!s?%!$00&2!$00-2!$0?$!s[0O2pB1000!s++125!s+$6f0Q1If4f1f2O4i277__arith!t{$7O4!t3$KQ1MO2eO4O4i282H!t}%8i292H!u?%9i2:3fmt!s3$:i2;2Fm!s2$;o").
Qed.

(** 11/0 .. 11/2: a static format in formats[4][4], no "%s" string. *)
Lemma c11_pre_static : forall (spv Fm : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (P : Prop),
  FMT_D_A <= Fm -> Fm + zlen fmt + 1 <= FMT_D_A + 16 -> IcptSnB.str_bufs slots args = [] -> P ->
  (args <> [] -> Fm + zlen fmt + 1 <= GzPrintf.FMT_HI)
  /\ (forall str w ws, args = [GaStr str] -> slots = w :: ws -> spv <= bv_unsigned w)
  /\ (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
  /\ P.
Proof.
  intros spv Fm fmt args slots P H1 H2 HSB HP.
  split; [intros _; unfold FMT_D_A, GzPrintf.FMT_HI in *; lia |].
  split; [intros str w ws -> ->; cbn [IcptSnB.str_bufs] in HSB; discriminate |].
  split; [intros _; exact (c11_lits Fm fmt H1 H2) | exact HP].
Qed.

(** 11/3: "%s" at FMT_S_A, its string at or above the call's sp. *)
Lemma c11_pre_s : forall (spv : Z) (str : list Z) (w0 : word) (ws : list word) (P : Prop),
  spv <= bv_unsigned w0 -> P ->
  ([GaStr str] <> [] -> FMT_S_A + zlen FMT_S + 1 <= GzPrintf.FMT_HI)
  /\ (forall str' w ws', [GaStr str] = [GaStr str'] -> w0 :: ws = w :: ws' -> spv <= bv_unsigned w)
  /\ (IcptSnB.fmt_atA bsegs FMT_S_A FMT_S ->
        exists L k, In (L, k) ACC_LITS /\ L <= FMT_S_A /\ FMT_S_A + zlen FMT_S + 1 <= L + k)
  /\ P.
Proof.
  intros spv str w0 ws P HW HP.
  split; [intros _; unfold FMT_S_A, FMT_S, GzPrintf.FMT_HI, zlen; cbn [length]; lia |].
  split; [intros str' w ws' _ E; injection E as <- _; exact HW |].
  split; [intros _; apply c11_lits; unfold FMT_S_A, FMT_S, FMT_D_A, zlen; cbn [length]; lia | exact HP].
Qed.

(** 11/4's default: no argument, the format on the stack above FMT_HI. *)
Lemma c11_pre_default : forall (spv Fm : Z) (fmt : list Z) (slots : list word) (P : Prop),
  GzPrintf.FMT_HI <= Fm -> P ->
  (([] : list gz_arg) <> [] -> Fm + zlen fmt + 1 <= GzPrintf.FMT_HI)
  /\ (forall str w ws, ([] : list gz_arg) = [GaStr str] -> slots = w :: ws -> spv <= bv_unsigned w)
  /\ (IcptSnB.fmt_atA bsegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
  /\ P.
Proof.
  intros spv Fm fmt slots P HF HP.
  split; [intros E; exfalso; exact (E eq_refl) |].
  split; [intros str w ws E; discriminate E |].
  split; [| exact HP].
  intros (_ & _ & _ & FH & _). exfalso. unfold zlen in FH. lia.
Qed.
