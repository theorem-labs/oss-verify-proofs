(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import RT_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require IcptSnA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessCase11W.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessCase11Pre () := KReplay.lz_vm "##;YI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00C56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4GzAH>HarnessCase11W7FMT_D_A!tL<3add!tMi2Gz6GzDe!sc$enK!vL?2!sD=8positive03!sKG!sp-!w>$5Logic2ex01I!s@;0!s@83and00C4!vG&5Lists4List2In!xL=prod00K!sFA1!w%i1A8RT_iface8ACC_LITS!vCG1K!ug<!sA92or02!v^:q!ud?!{R$2!sFB!tB=!s@:eq01I!w_'9micromega:ZM!s1';!{=%!vx$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'!zJ,!su35eKind!zR=uni!t\?4ki!xh%!t|D4K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op2!#3D-!v=81!sF<6option!tZ8!v?35!wj<8B!sJ&!sH6!zw-CZ!sT$Checker_sou!xG?bool!}5?!sF$1!t@A=!t@0C!{7<4find!#7l?1".
Local Open Scope Z_scope.

(** A static format inside formats[4][4] lies in its ACC_LITS row. *)
Lemma c11_lits : forall (Fm : Z) (fmt : list Z), FMT_D_A <= Fm -> Fm + zlen fmt + 1 <= FMT_D_A + 16 ->
  exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase11Pre ()) [] "#$8Yp%1p%2p%3p%4p'2g0000S10g000NS11Q10O1g000nS12g001JS13f1O2Q!s5$2lS14Q14f2g003IS15Q10f1O2O2g004^S16g005<S17O!s[$4Q13Q!s;%aS18Q!s%,7O1O1S19O1S1:O1S1;O1S1<!sq&6FS1=Q10Q!ti$6`!s1+7:S1>g007US1?g007l!sA%O2S1@g008LS1A!s9%f1f0O4g008lS1BO3Q1>Q12f1f5!uE$!tk$4f5Q!u;%4O2O2Q16Q!u1+!sf$2!s$%i201kpB0120O2i211L!s3$1!sW$!uM/8g00:FS1CQ1C!s@2!s8$!u\$DO1S1EO1S1FO1!u~%G!s/%!s$,S1HQ!uy'!u0$?Q1@Q!uR'Q1Hf0O4Q!uN,Q1Hf4!uO/4!uO&3O2S1I!uR2!sf%!uS&!uN%Q1<g00:k!t85Q1<O4S1J!t<$S1K!t?,3!t?/3!t?&2!vh4!sj&2S1LO2O2S1Mg00;FS1Ng00;`S1O!t@16!vX7!vp+CQ1FO1S1PO1S1QO1S1R!v[5S!sl'!s]+!z/&TO1S1U!s2%VO4Q1JO3!ui'Jg00<:S1W!t]C8!tZ-P!tK3!t&%X!s^$!sL%!tB$Y!s>%ZO4S1[Q!t2EC!s54!yH$\O1S1]O1S1^!sw%_!tH3`!st-CQ!|p%aO1S1bO1S1cO1S1dO4S1e!tS4`!u&'CQ!}J%fO1S1gO1O4S1h!u&L!s++\!t_%iO!v>6j!v>-!s++!wj&kO1S1lO1S1m!sU$4S1nQ!w\H!v'2!sL$!uw$oO4S1p!u9I!s%%^!u+5!{o&q!tZI!sv+!wt$rO1S1sO1S1t!tr6UO1S1uO4S1v!trI!sk77!vI%wQ!{#K!t]$x!sp3!tU$y!tUIx!tU6!x#$zO4S1{!vGLCQ!v?%|O1S1}!t`8~!t`I}!t`68Q!}4&20O4S21!xuL|!ss1O1Q!uO$22!xpO!{e6Q!~e$23!sm4j!sp:;!u5%4O1S25O1S26O1S27O1S28!xd$29!}UO!#6J-D!tm5!tu,!sj'28O1S2:!s=$4S2;!|WOC!tA1fO1S2<!tCA2!{1%2=!t6L!uW/8Q1g!sr%S2>!t1<6!t1%?!vVQ!sw=!s[3cO1S2@O1S2AO1S2BO1S2CO1S2D!tG%E!}]L8!uX1gO1S2FO1S2GO!uZ$H!t_C!wE+!#6^$2IO1S2JO1S2K!sU%S2LO4S2M!xEN!tDB!u#$!t7%NO1S2O!t7'PO4S2Q!~wO!s+$2GO1S2!#>#3!tD$!u3%S!x7L!sw%RO1S2TO!u;BaO1S2UO1S2V!sE$4S2W!yHN2TO1S2X!t27!s|%YO4S2Z!w>K!sp6!vo%[!voR!tk%!y[$\O1S2]!s~3O!vw,^!zgRCQ!sz%_O!x_$`!s}41oO4S2a!veK2!#4P3!v]$V!wT%b!upN!}6%c!su71CQ!#DD%2dO4S2e!ukK!su=l!s5$4S2f!tqL!sx%BO1S2!~D$h!t&4!#:`$i!tlLh!tl;8Q1kO1S2jO!uk$kO4S2l!vjO!to$m!to:n!toL!sh6!{z$o!vSO!sq%AO1S2pO1S2qO1S2r!t$416Q2O!wZ%s!toL!sm6!y8$t!~eO!t_$u!sp4!w=%v!~]L!sh516Q1m!uI%w!#5WQ!vH$!#CG1O!y8-bO1S2y!t&%z!y0OxO1S2{!s}88Q2NO!z/$|O4S2}!wLL!su6VO4S2~!y=R!st%@O1S30O1S31O1S32O1S33!t04!tr$34!trK!sh6!tr$35!v[N!tZ%6!sp56Q2KO1S37O4S38!tbL!sp6ZO4S39!#4BP!vF%:!ss3O1Q2dO4S3;!suQ1CQ!wE%!#D67!uc$:!z7$3=!t#R!s2'!zw$1S3>!s,%?!t4:5!t4%@!whO:O1S3A!su7!sG%2JO1S3B!tG%CO4S3D!~?K!s}6!sh%!#D[O8Q3<O1S3F!ss3!uk&4O1S3GO4S3H!#4rM!su8!sm%I!uVK1CQ!wQ8!{<%J!#4oN!tb%!#H\%S3K!sz4!}2%L!wAL!sh5!~^%M!y2LGO1S3N!tU36Q2j!y|%O!tZH!sh420O4S3P!sc'J!xyOQO!v<$Q!tc6IO1O4!t`I!se61!#Jl'3RO4!vAL!#I73Q!se8!#`L$DO1S3S!sE6X!u7$<!u78!#]Z&2U!t/$4!zYL!}r%]O1S3!#J493BO1S3U!szK!vZ%!sr7!uK8!#5-=8Q!#Gs%3V!sr5UO!#:@L!se52d!tYM!#IA6VO4g00<ZS3WQ1@O1O3!s$7S3XO3S3YO3S3ZO3S3[O3S3\O3S3]O3S3^O3S3_O3S3`O3S3aO3S3bO3S3cO3S3dO3S3eO3S3fO3S3gO3S3hO3S3iO3S3jO3S3kO3S3lO3S3mO3S3nO3S3oO3S3pO3S3qO3S3rO3S3sO3S3tO3S3uO3S3vO3S3wO3S3xO3S3yO3S3zO3S3{O3S3|O3S3}O3S3~O3S40O3S41O3S42O3S43O3S44O3S45O3S46O3S47O3S48O3S49O3S4:O3S4;O3S4<O3S4=O3S4>O3S4?O3S4@O3S4AO3S4BO3O3Q1NQ!#j#%[!#hd0Q4B!sE0e!sE3A!sE0h!sE3@!sE0n!sE3?!sE0p!sE3>!sE0q!sE3=!sE0v!sE3<!sE0w!sE3;!sE0y!sE3:!sE0{!sE39!sE0~!sE38!sE/21!sE37!sE02!sE36!sE03!sE35!sE09!sE34!sE0;!sE3!x^02=!sE32!sE0?!sE31!sE0E!sE30!sE0M!sE23~!sE0Q!sE3}!sE0S!sE3|!sE0W!sE3{!sE0Z!sE3z!sE0!{N33y!sE0^!sE3x!sE0a!sE3w!sE0b!sE3v!sE0!|S33u!sE0f!sE3t!sE0i!sE3s!sE0l!sE3r!sE0!}933q!sE0o!sE3p!sE0s!sE3o!sE0t!sE3n!sE0!}X33m!sE0!}X33l!sE0z!sE3k!sE0}!sE3j!sE0!}X33i!sE/3!#w31Q3h!sE05!sE3g!sE08!sE3f!sE0!}X33e!sE0!}X33d!sE0!}X33c!sE0@!sE3b!sE0D!sE3a!sE0!}w33`!sE0H!sE3_!sE0I!sE3^!sE0J!sE3]!sE0L!sE3\!sE0!#3C3[!sE0O!sE3Z!sE0P!sE3YO3g00=:!sG&1!tk4X!sG%TS4C!s9%O2!#?88!s$~!s$$Q1Ke!#AE%3Wg00=nS4DO1Q11Q4DO1g00>Z!$,h$?8!$%'%f1g00?VQ10O1O4g00@4!$/u&@RS4Eg00A6S4F!s;'AaS4Gg00B@S4HQ4Hg00B`S4Ig00C@S4JQ!sQ&Q4GQ!sG$Q!sB%dS4K!tI%DOS4LQ10Q!s+$g00E2S4M!u,$7O2S4NQ!s4&!$%5%2!v|$EUS4O!#Cn&!s=,F8S4P!sp%Q!sF&HO2S4Q!s4'<!wR$4g00F_S4RO7S4Sg00G?S4TQ4HO1Q4E!u&7Q!uA9Q!u<$Q4QQ4PQ4NO4Q!sz%UQ!su&g00Ga!s`9UQ4SO7O8O8g00H!tD-IO2g00Hgf0f2Q4Cg00IYS4Vg00J9S4WO2Q1OQ!s6%Yf!w|$Q4WO3dg00KE!vb%Kdf1O3O4i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!$0%$6!#G~&!$/P&0!$5h$!$/H+L!$/n%H!s?%!$0,&2!$0,-2!$0<$!s[0O2pB1000!s++125!s+$6f0Q1If4f1f2O4i277__arith!t{$7O4!t3$KQ1MO2eO4O4i282H!t}%8i292H!u?%9i2:3fmt!s3$:i2;2Fm!s2$;o").
Qed.

(** 11/0 .. 11/2: a static format in formats[4][4], no "%s" string. *)
Lemma c11_pre_static : forall (spv Fm : Z) (fmt : list Z) (args : list gz_arg) (slots : list word) (P : Prop),
  FMT_D_A <= Fm -> Fm + zlen fmt + 1 <= FMT_D_A + 16 -> IcptSnA.str_bufs slots args = [] -> P ->
  (args <> [] -> Fm + zlen fmt + 1 <= GzPrintf.FMT_HI)
  /\ (forall str w ws, args = [GaStr str] -> slots = w :: ws -> spv <= bv_unsigned w)
  /\ (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
  /\ P.
Proof.
  intros spv Fm fmt args slots P H1 H2 HSB HP.
  split; [intros _; unfold FMT_D_A, GzPrintf.FMT_HI in *; lia |].
  split; [intros str w ws -> ->; cbn [IcptSnA.str_bufs] in HSB; discriminate |].
  split; [intros _; exact (c11_lits Fm fmt H1 H2) | exact HP].
Qed.

(** 11/3: "%s" at FMT_S_A, its string at or above the call's sp. *)
Lemma c11_pre_s : forall (spv : Z) (str : list Z) (w0 : word) (ws : list word) (P : Prop),
  spv <= bv_unsigned w0 -> P ->
  ([GaStr str] <> [] -> FMT_S_A + zlen FMT_S + 1 <= GzPrintf.FMT_HI)
  /\ (forall str' w ws', [GaStr str] = [GaStr str'] -> w0 :: ws = w :: ws' -> spv <= bv_unsigned w)
  /\ (IcptSnA.fmt_atA asegs FMT_S_A FMT_S ->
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
  /\ (IcptSnA.fmt_atA asegs Fm fmt -> exists L k, In (L, k) ACC_LITS /\ L <= Fm /\ Fm + zlen fmt + 1 <= L + k)
  /\ P.
Proof.
  intros spv Fm fmt slots P HF HP.
  split; [intros E; exfalso; exact (E eq_refl) |].
  split; [intros str w ws E; discriminate E |].
  split; [| exact HP].
  intros (_ & _ & _ & FH & _). exfalso. unfold zlen in FH. lia.
Qed.
