(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateEqB.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeS1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeS2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeFR.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateSafeTY.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateEqF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefInflateEqS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateEqB () := KReplay.lz_vm "##o?I99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z<InflateState2iw00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tVm7is_mode!syn3w_s!suoLENC:!su_=Ref!sx&EqB5Frame2FP!s{u3FPr!xB29Datatypes4unit!x&qamodify!syn4LOAD!sva;!sv&Fast<i!s2%_fast!upoRESTORE!}Gn=!ty'state00!t%n5icall!syrregs00K!#4@p1!#4@73and!zwc6ZIface7arr_len!xzn9ic_outbuf!#4rpc!sun<ic_total_ou!{no6ir!sxr3w_rC!xs8no!t6pMEM!#4fnSYNC!sva@!#7w+SafeFRH!#4k-_frame_proo!y~o9iset_bits!s{thold!#6qnir!syw!uqr>icset_avail_i!#3mn=!t$%next!t#q?!u%/!~'q>!u&-!#4#tp!sxp7ir_lef!sysnex!syshaveC56Stdlib6ZArith6BinInt1Z2l!#Gqn;ic!x++!#JK8or00!t[>!urb!#=L-get!#8g78eq_ind_!#Fx=prod!#A5b!#E,-3ffs!#MT3!t>,6option!#@Ab!#IX/F8ff_loopo!s{spost!s{p4ffx!swp7ff_fin!szp=!vm'!#Q4$!x9;3sn!#9hn4TYPE!svn3BAD!}N84True00K!{yA1!tYn!#>3$!#Tyd!|v/6f!#>1e!sw2!#@zsc!un$sg!s{n<!s{%!#Jtf!ut/4f_ob!sup!#?ob!su/5f!#>bd!#8~%6wrap32!#8_<bool!#:V=3lt!vFn6x_last!t<=addK!#_V>2!sD=8positive01!sKG!spH3!tx=su!v6n5x_e!#6\o6wset_r!#W:m!#X5%!#5~n:!#B1&!#I;o;ic!#K;v<!s}+!#I5p7is!#O3ts!#8&r5ir!vmq6ir_retK!#]{;1!#F`76!#F`$!#>#75False!#kw>!~7,0K!#>i<!tH99!t+$_i!}]c!#BZ0@!#X#/eqo".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma match_copy_len : forall win ob put from copy,
  arr_len (fst (fst (fst (match_copy win (ob, put, from, copy))))) = arr_len ob.
Proof.
  intros. unfold match_copy. cbn [snd].
  apply (loopZ_ind (fun st : arr * Z * fromptr * Z => arr_len (fst (fst (fst st))) = arr_len ob)); [|reflexivity].
  intros [[[o p] f] c] H. cbn [fst snd] in *. rewrite arr_len_set. exact H.
Qed.

Section Frame.
  Variable NO : Z.
Variable T0 : Z.
Variable O0 : Z.

  Definition FP (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ ic_total_out (w_c w) = T0 /\ ir_out (w_r w) = O0
    /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC.

  Definition RETOK (rc : Z) (w : iw) : Prop := rc = Z_NEED_DICT /\ ic_next_out (w_c w) = ir_put (w_r w).
  Definition FPr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FP w | ALeave w => FP w | ARet rc w => FP w /\ RETOK rc w end.

  Section Rules.
    Context {A B : Type}.
    Lemma FPr_bind : forall (m : AM A) (f : A -> AM B) w,
      FPr (m w) -> (forall a w', FP w' -> FPr (f a w')) -> FPr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FPr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FPr (f a w') -> FPr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Lemma restore_fp : forall w, FP w -> FPr (amodify RESTORE w).
  Proof. intros [s c r] (F1 & F2 & F3 & F4 & F5). unfold FPr, amodify, RESTORE, FP. cbn [w_s w_c w_r] in *. sacc. repeat split; assumption. Qed.

  Lemma fast_fp : forall w, is_mode (w_s w) = LEN -> FP w -> FPr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflateEqB ()) [] "#%%Up%1p%2p%3p%4p%5p'2g0000S10Q10g001@S11g001ZS12g0028S13g003KS14f0O1O1g004ZS15O3g005iS16f!s<%7>S17g008TS18g0094S19!s}%:GS1:g00;WS1;g00<n!sr%O1i202w0pB0120S1<f2O2O2pB1000!s+%f0g00>AS1=g00?\S1>g00@oQ11Q12Q13Q14g00BBS1?f2f1f0O3O1O1Q15O3Q16Q1?f3f2f1O3!ts$CRS1@!sc%g00CmS1A!s1%E:S1Bg00FOS1CQ1?f4f3f2O3S1DO1S1EO1O2p,2NOO3Q!sh-G^S1FQ1EO1p,2T0!sC1I6S1Gg00JHS1HQ1DO1!sM$O!sM%g00KWS1I!uA/!sK&S1Jg00L0S1KO3O1Q!sK,Jg00M?S1L!u]$!vL$Q17Q18Q19Q1<Q1?f5f4f3O3O2O2f0!s^'A!s+$BQ!uR%6f5f4!vG%!uL5Q1F!sM&7f6f5O3S1M!u0&!uW0Q1GQ1HQ!sC+!uM&Q!uH3!sF$S1NQ!uC4NQ!u>1!tO48f7f6O3S1O!tO?O!tOB!sF$S1P!tO5P!tO-!ve39f8f7!ve3!tg':f9f8!v_%!td;?f;f:f9O3S1Q!toB!sF$S1R!to5R!to0!t04<f;f:O3S1S!t0B!sF$S1T!t05T!t0+!uw3=f<f;!uw3!tH'>f=f<!uw+!tE;?f!sP$!sN%S1U!tM5U!tM-!sf7@f?f>!sf'V!sf5V!sf&!u33Af@f?!u3,!s~4BfAf@!s~%!s{5!sK'CfBfA!sK'!t5$g00NOg00P7S1Wg00QLS1XfDg00RaS1YfBO1O2g00T4S1Z!s4%S1[g00UGS1\g00VaS1]g00X:S1^g00YUS1_fCg00ZoS1`!sg+\AS1a!s4+]TS1b!s4+^gS1c!t''dfBO3Q1;Q1?Q1[Q!s6%O1Q10!#3i$`:S1eg00`VS1fQ1\Q1]Q1^Q1_fDQ1`fC!wA%a!s/'b!s/'c!s/%S1gO1S1hQ1fQ1C!#7\%!zI/!#3_+!sC'S1i!s=-g!s9%jO3!#5j$amS1kg00bGS1lf0Q!tc2EQ1`fD!tc'!s/&b!s/'c!s/%S1m!s,%nQ1e!th&1O1O1f0!|7%1!t:%bcS1o!tn,2!sI$1O3Q!s<,!tI-FQ1`fE!tI'!s/&b!s/'c!s/%S1p!sj%S1qO3!#:A$i211ipB112!}^$i222w1pB212!vG%eQ!v^'!wn'WQ1XfEQ1Y!w4'Z!s/'gfC!{T'r!w0;!s?&!vq%Q1kQ!u~-!t00FQ1Y!vY'Z!s/'mfDO3O1S1s!vP3!v5-!sn1GQ1Y!u~'Z!s/'pfE!tx't!vu'!v1+!v+'Q16Q1:Q!t:'!tu'pO1!s-$t!uY;!tN1HQ1YfF!tN'!s/&!x$-GQ1`!s='a!s/'b!s/'c!s/%S1ufF!u$%!s>%!t;+uO1O2!vk,!zT6HQ1`fG!t/'!s/&b!s/'c!s/%S1v!s6%!wQ7IQ1Y!sV'Z!s/'vfG!va'w!wQJJQ1YfH!sn'H!v%4IQ1`!s='a!s/'b!s/'c!s/%S1xfH!xs%yO1S1z!{}4x!s8%!x=5!wq5w!vl2v!vl9x!v:/z!udJKQ1YfI!ud'I!ud4JQ1`!s='a!s/'b!s/'c!s/%S1{fI!xg'S1|!ua2{O1S1}!ud5!zy'y!zy'!un/|!ui,}!yRBLQ1`fK!tr'!s/&b!s/'c!s/%S1~!v>/!u|1MQ1Y!sV'Z!sV&20Q1~fK!x3$21!~$LNQ1YfL!sq'!s/$S2!vr1MQ1`!sI'a!s/'b!s/'c!s['3fL!vr'!vo12!ta$4!vo5g00d0S25!#J1$dNS26g00dnS27g00f>S28Q26Q12Q28Q12!t5%9O1S2:!sY%f`S2;Q!up+S2<g00h5S2=!uT&OQ1YfM!uT'!s/$S2>!uT0NQ1`!sI'a!s/'b!s/'c!s['?fMg00iJS2@Q2>Q2?fMO3g00j[S2Af!w4%6i231xi241fi252mmn20011230001211241!uc$!wY'!#;\&24!yH%6Q1:!#:U$i263FRL!vE$6pB0!vK%ko!ub,Q28Q29p-0g00mIS2BQ27Q2:Q2<O3!vS1p-0f0!zJ$1Q12f1g00mfS2CO3!s8-o6S2DO3O2S2Ei271pi281mi291o!u;&7!u;$0128129S2Fg010ES2Gn1!uY'210!sM$Q2;Q22Q!y#%Q26!th%O2!s1+!u2+Q!u,'f0O3Q2FQ!su8!#8Y4!so+10f1Q!x\+SQ1YfQ!x\'!s/$S2H!x\0RQ1`!sI'a!s/'b!s/'c!s['IfQQ2@Q2HQ2IfQO3Q!xR,!xB7!#973!t@-PQ1`fO!t@'!s/&b!s/'c!s/%O1!xp,!uT02!uT,TQ1YfR!uT'!s/$S2J!t:0SQ1`!sI'a!s/'b!s/'c!s['KfR!uT$JQ2KfRO3S2L!uWF!zK%i2:2HM!s2$:f0!x>;g010aS2M!xL&1f0O4!xP>!sf$!sl+f0!xyQ1=Q1>Q1!sm+!s8&O2S2Nf1!{s1Q2Nf!sO$12!s1&M!sT%g011AS2O!w3%!w9&ZQ1YfX!w9'!s/$S2Pg012VS2QQ2Af8!xi%g013gS2R!s9-S2Sf2!s@$58S2T!wh$\Q1_Q1]g016MS2U!x&0YQ1`!t:'a!s/'b!s/'c!tL'Vg017eS2W!tL194S2X!s9+S2Y!s<$:CS2Z!s<-[!s<$;SS2\g01<_S2]Q12g01=?S2^Q2Yg01=\S2_!y5$PQ2VfXO3S2`O1S2a!sc$>mS2bg01?JS2cg01?hS2dg01@MS2eg01A2S2f!#<H%2gg01AWS2hQ2aQ2YO2O2Q2hQ2g!s+$YQ2aO2O2n010!s#$20000!uf$2\Q!ti$Q2^Q2[g01B4S2iQ!tW%jO2Q2bQ2cQ2dQ2e!s%7!tP&!s$/S2k!tD$jQ2[!tW+!s9%[Q2j!tW210!x3&lf0O2O4!y>+Q!y92YQ1YfW!y9'!s/$S2mQ!y4%7!wf%Q!y/%!s4&S2nf!sU$!y#,Q!xz2XQ1`!s{'a!s/'b!s/'c!t5'oQ!xu%!t5+X!s4+S2pO2Q!xk%!s7&q!vv3pQ!xW&mQ2ofWO3S2rO1S2s!v~&!wl%sQ2p!x#2pQ2s!x#GqQ2iQ!sz%t!sz&!w7%tQ2q!wJ2qQ2t!wJ;uO4i2;3msg!~q%9!~q$112;01i2<4mode!#:D/112<129!w{,!wx/VQ1YfT!wx'!s/$S2v!wx&4!wx0!s4&S2w!wt?UQ1`!sw'a!s/'b!s/'c!t1'x!wt&!s{$S2y!ww+!s7&z!ww+!s7&{!vn3z!ww'vQ2xfTO3S2|O1S2}!ww0}Q2z!ww2zQ2}!wwG{!ww$!sz$~!ww0~Q2{!ww2{Q2~!ww:30O4!wp%5!wp'701Q1?f1f0fVO3i2=1si2>1c!#9c/012=12>!wI&!#84'2xO!#;e&g01CDS31!#8E6Nf2!#8:I!}z3[Q1YfY!y$'!s/$S32!y$&9!y$0!s4&S33f2O2S34Q!#8%0!y23ZQ1`!t%'a!s/'b!s/'c!t;'5!y2&!t,$S36!y2+!s7&7!y2+!s7&8!x%237!y2&32Q35fYO3S39O1S3:!y2/3:Q37!y2137Q3:!y2F38Q2iQ!sz%;!y2/3;Q38!y2138Q3;!y2;<!#6O52Sf!t>$l!yN'!~@/S3=!~;MWQ1YfU!x9'!s/$S3>!x9&5!x90!s4&S3?!x/?VQ1`!sw'a!s/'b!s/'c!t1'@!x/&!s{$S3A!x/+!s7&B!x/+!s7&C!v~3B!x/'>Q3@fUO3S3DO1S3E!x/0EQ3B!x/2BQ3E!x/GC!x/$!sz$F!x/0FQ3C!x/2CQ3F!x/;G!~;?WO3!~17S3Hg01DVS3Ig01EiS3JQ1CQ3HO1S3KO1g01G?S3LQ3K!#[O$!s;&HVS3M!s3'InS3NQ14!s]&O!s;$KAS3PQ!s3&LTS3QQ1H!sH&RO1Q1GQ3R!sC$MeS3S!s3$O9O2!#FN&!#FH%1!#Dh&!#3D,F!#EEB!#3s21Q!zi:!v;&X!v;9!#5F2!z=/WQ1`fV!z='!s/&b!s/'c!s/%S3TO!#J_'!#5s2!ts32!#5hF\Q1YfZ!|U'!s/$S3U!|U&:!|U0!s4&S3Vf!yZ$!#5e?[Q1`!s~'a!s/'b!s/'c!t8'W!|\&!t&$S3X!|\+!s7&Y!|\+!s7&Z!{S3Y!|\'UQ3WfZO3S3[O1S3\!|\0\Q3!#Ek13YQ3\!|\GZ!|\$!sz$]!|\0]Q3Z!|\2ZQ3]!|\;^!#5e533f1O2Q3<!#5e6!yw?Y!}4;_Q3IQ!}&&_O1S3`O1Q3LQ!s-$1f!s-%3M!s-&!|s%!sN$aO1Q3PQ!s-%!|i%!s>$b!|i&bO1Q3S!s-$!|d60!z:0!z5$!#W-'2Q!#W%,2Q!#V|$!#OGD!zx%1!zx<]Q1Yf[!zx'!s/$S3c!zx&;!zx0!s4&f4O2S3d!zxB\Q1`!s~'a!s/'b!s/'c!t8'e!zx&!t&$S3f!zx+!s7&g!zx+!s7&h!yo3g!zx'cQ3ef[O3S3iO1S3j!zx0jQ3g!zx2gQ3j!zxGh!zx$!sz$k!zx0kQ3h!zx2hQ3k!zx;!#M063Vf3O2S3mQ3^!z{7!zg'\!#5`H3WO!#5-;!xy'2!xy<^Q1Yf\!xy'!s/$S3n!xy&<!xy0!s4&f5O2S3o!xyB]Q1`!s~'a!s/'b!s/'c!t8'p!xy&!t&$S3q!xy+!s7&r!xy+!s7&s!wp3r!xy'nQ3pf\O3S3tO1S3u!xy0uQ3r!xy2rQ3u!xyGs!xy$!sz$v!xy0vQ3s!xy2sQ3v!xy;w!xy33dQ3l!xo?]!#4X:x!#4X,xO1S3y!#4X%y!#4X%y!#4X%y!#4X+!sN$z!#4X%z!#4X+!s>${!#4X%{!#4X%{!#4X<!#4J'3Q2CO3S3|!s6,DO3S3}O2Q25Q1!$/H$!sY$!#4^,3qO2S3~f!$+&0!#f`$!xx$=!y|%!$0,%S40!$-_-f^!$+h'S41!$'a-f]!$&1'S4!$%L/f6!$$92f6!$/h/O2S43!#`G&?1zpB012?!u+1f!t`-4!uz,5!#7F-5!uw$Q43f1!t6+!sE$!v+$Q2C!sv$!uj7?!uj0!ug0`!$/Q7f_!$+o7f0!ua40!ua+S45!ud%i2@2md!u\$@S46g01O7S47!tf6>!wR28!ti0_!wR-9!tl0^!wR-:!$,x/2C!tp$S4;O1S4<!s?1LO3S4=O1S4>O2S4?O2S4@O2f2Q47Q49Q4@fU!s1$:Q4?fQ!s1$<Q4>Q4;g01ORS4A!w/-2p-0f0g01OnS4Bg01PKS4C!#di%GQ4BQ4Bn!#>d&3!}f$!}k&S4D!sB'?00030010127!s'$i2A1e!vZ$AS4Eg01Q0S4FQ1Kf0O6Q!t6$QLQ4Bf0O2S4Gi2B2H0pB212Bi2C1H!sa$CQ4<eQ4=Q!u#6!tg$!tu&!s-+D!t}5!t_'00!sBB!u>9!u9%Q4FQ1L!u1&Q4G!tw%!tr'>eO4S4HO4O4O4f7f0O!#pu$Cf0O!{I-D!{I,DQ46!w]$!y@$!y+%!xp3D!xp&IO1S4J!s?1!xp$KO1S4LO2S4MO2S4N!xp/N!xp,M!xp&JQ4LQ4I!vj'DQ4EQ!wX/!uM4JeQ4K!sU,!wABB!yC%!y@9!wA|L!wA$O!wA9n2!tO+211000!s'$!sF$6!#>V'!#<P$fVO6!~701BQ2TQ3lf!~p$PO!#?10e!#3/$QO3S4R!$$E52TQ3wf2O2S4S!#4`9Q4S!$=48!#:Q$4S!#:I$!s-$1f!s6&M!s-&NQ3o!#:A%!s-$Qf\O1Q1G!s,$3S!uJ$9S4T!$;E;3oO1S4!$;844U!#8A1!#8>$eQ!u]81CQ1?!$:+$Q3oQ4Sf\O3S4VO1S4WQ1CQ!s1%XQ4TO3S4YO1S4Z!v-<Z!$@<;4YO!$=`?!sF%S4[!uF5[!uF>6Q31Q4VQ4T!#=Y+e!uZ93dQ4Pf[!$#z%2Q4Q!#Dw'4V!wy'X!wy&X!wy&X!wy&!s-$NQ4W!wy%!s-%Q!uO$!v>$!x&%Q!s-$3S!s-$!#?<-!#6E$:i2D2mg!s2$Df0O1Q2E!#>~>XO2!#>{&44!#:-/\!#;q8[!#;q84!#;q34!#>T3]!$#B,!#>O16!x[-kQ3|Q3}Q4]!#>8'4!#>87!#@[$!#@G$42Q!#=#&!#<y&^Q!#<t'3~!#<c'_!u[0]!#<c,`!u^0\!#<c,aQ!#<+$b!#6:'`Q4bfS!s1$aQ4?fOQ!#8#'5!#8#74!#8#2!tl$!t\%!tH%4aQ!#7H$c!t4/c!t4,MfOQ!#4r'5!#4rV!|c$fT!#4r43<!#4h15!#4h$dO3S4e!~163^!}V;3^!#4^>3^!{c%!s-$1f!s6&M!s-&NQ3m!#4^%!s-$QfZ!#4^$Z!#4^$Z!#4^$f!#4^<mO1S4g!~>5g!~>;!uS7!#4^/mQ3^fZO3S4hO1S4iQ1CQ!s1%jQ4fO3S4kO1S4l!#4^;l!#4^<k!#4^A!sF$S4m!uF5m!uF>!#3u$hQ4f!#4^D4Q3<fY!#4^+d!#4^+h!#4^&j!#4^%j!#4^%j!#4^%j!#4^%i!#4^%i!#4^+!v>$n!#4^%n!#4^%n!#4^7!#Nn&1!#Nn$?01!s>$9!}|%f1f0O2!#\n'1!#\n$?!sF'7!#58$G!#58=2yO2S4o!#M863A!#JC8V!#5P8U!wr;fWO!$N>6!s=%!wm6!#5W5!#J?$!$A}$4p!te,!#4p'4o!tx7U!#4m,q!t{0!#=j+S4r!t~3V!t~+S4s!s@5!u%$S4tO2S4uO2S4vO2f0Q47Q4qQ4vfK!s1$rQ4ufG!s1$sQ4tfCfB!#4J$O4!#3~2TO1O2fN!#3~4!#X@=TQ1`fS!#4E$a!s/'b!s/'c!s/%S4wQ4p!#X4'!v^&x!#X4'!s7&y!#W'14x!#X4%!#ZS$UQ1Y!t#'Z!t#'zQ4wfSO3S4{O1S4|!#XN-4|Q4xO!#XN/4xQ4|O!#XND4yQ2iQ!sz%}!#XN-4}Q4yO!#XN/4yQ4!#|22!#XN&4!$BI%!vh'4w!s=$50O3S51!#7X60!#4P:30!#7X?0!#7X%0!#7X%0!#7X%!s-$NQ2w!~]%!s-%QfT!#7X$T!#7X$TO1O9S52!#5=;2wO1S53!|M453!#589!uS8!#7X-2wQ30fTO3S54O1S55Q1CQ!s1%6Q52O3S57O1S58!v-;58!#7X;57!#7X@!sF%S59!uF59!uF>6Q31Q54Q52!#7XC!#bK$4z!#b1%!#7_&!#b1$!s4&S5:Q4~fS!#7}'50!#7}'54!xF&56!xF%!s-$1f!s6&M!s-&NQ55!xF%!s-%Q!ut$!vc$;!#7}$!s-$3S!s-$!#7}D701!#AC+!uJ0!$&471!$&4YXQ1Y!#tW&Z!#tW%5<!vJ&6!vJ0!s4&S5=!#sJ93T!#7<%!s^+X!s4+S5>!#3j'!s7&?!~G25>!#3j%5<Q3TfVO3S5@O1S5A!#3P-5AQ5>!#3P05>Q5A!#3PE5?Q2iQ!sz%B!#3P-5BQ5?!#3P05?Q5B!#3P95C!#js6?!#rm$G!#rmK!$%Q12J!w<&2!w<0!s4'!w222K!w2&2!w20!s4$S5D!w2+!s7&E!v%3D!w2$LO1S5F!v}0FQ5D!v}2DQ5F!v}GEQ2i!sz&G!v}0GQ5E!v}2EQ5G!v}9!$$G>T!#nPH2!$S3$5HO!#nS9!$3PT2n!{['2u!xl65=!xl$5C!xlU5:Q4~!uk?U!#kL95I!#kL+5IO1S5J!#4O%J!#4O%J!#4O%!s-$NQ14!sN&K!#4W%K!#4W+!s>$L!#4W%L!#4W%L!#4W1!#4;6=!$K$&Q!$J~$2O1f1O!~`'!wI'1:Q2=Q!#>a%Q4{!#6z%f2!sP%!#5_/!s+$5!s+$4!#FL84129f!s]$2127!s+$:Q21g01Qk!$SC+f1O7i2E3_H!#O=$E!#BC$!sy'11!z8&12!s/&!#P'$i2F2_!#dU$F!sR=i2G2FR!tI$G!$[y&!$Yg+!$m_%DfCfBO3S5MO1Q1Y!w/$MO1S5N!#6o%Q!s0'!#CM+!x<$!sV$`!sD+a!s0+b!s0+c!s0'5N!#:T%1e!$ot/5MO2O2S5OeQ5Oei2H2F!vs%Hi2I2F!#EI$I!w#-!v+:J2F3!s2$J!sREK2F!#VK$K!sREL2F!#L#$L!sREM1!x'%Mi2N1r!s1$N!s+$>!s+$=!$~A&i2O3w_si2P3w_ci2Q3w_rn01!sw%13112O12P12Qi2R1w!sc$Ro").
Qed.

  Ltac fp_state :=
    first [ assumption
          | unfold FP; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end ] ].

  Create HintDb fp discriminated.

  Ltac fp_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FP w -> _ => intros ? ? (?&?&?&?&?)
    | |- FPr (ARun _ _) => unfold FPr; fp_state
    | |- FPr (ALeave _) => unfold FPr; fp_state
    | |- FPr (ARet _ _) => unfold FPr; split; [fp_state | split; [reflexivity | cbn [w_c w_r wset_s wset_c wset_r RESTORE]; sacc; reflexivity]]
    | |- FPr (abind (gs _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (gr _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (gc _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind aget _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (BITS _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind HOLD _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (us _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (uc _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (ur _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (amodify RESTORE) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind _ _ _) => apply FPr_bind; [|]
    | |- FPr ((if ?b then _ else _) _) => destruct b
    | |- FPr (if ?b then _ else _) => destruct b
    | |- FPr (match match_copy ?wn ?st with _ => _ end) =>
        let ML := fresh "ML" in let ob := fresh "ob" in
        pose proof (match_copy_len wn (fst (fst (fst st))) (snd (fst (fst st))) (snd (fst st)) (snd st)) as ML;
        cbn [fst snd] in ML; destruct (match_copy wn st) as [[[ob ?] ?] ?];
        cbn [fst w_s w_c w_r wset_s wset_c wset_r] in ML; sacc_in ML; rewrite ?arr_len_set, ?arr_len_blit in ML;
        let LL := fresh "LL" in assert (LL : arr_len ob = NO) by (rewrite ML; assumption); clear ML
    | |- FPr ((match ?x with _ => _ end) _) => destruct x
    | |- FPr (match ?x with _ => _ end) => destruct x
    | |- FPr (amodify RESTORE _) => apply restore_fp; fp_state
    | |- FPr (amodify _ _) => apply fast_fp; [cbn [w_s wset_s wset_c wset_r]; sacc; first [assumption | reflexivity] | fp_state]
    | |- FPr _ =>
        first [ solve [eauto 3 with fp nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fp := repeat fp_step.

  Hint Extern 1 (FP _) => fp_state : fp.

  Lemma NEEDBITS_k_fp : forall k n w, FP w -> FPr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3 & F4 & F5); cbn [NEEDBITS_k]; fp. Qed.
  Lemma NEEDBITS_fp : forall n w, FP w -> FPr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fp. exact HF. Qed.
  Hint Resolve NEEDBITS_fp : fp.

  Lemma DECODE_k_fp : forall k p index need w, FP w -> FPr (DECODE_k k p index need w).
  Proof. induction k as [|k IH]; intros p index need w (F1 & F2 & F3 & F4 & F5); cbn [DECODE_k]; fp. Qed.
  Lemma DECODE1_fp : forall p n w, FP w -> FPr (DECODE1 p n w).
  Proof. intros p n w HF. unfold DECODE1. apply DECODE_k_fp. exact HF. Qed.
  Lemma DECODE2_fp : forall p l w, FP w -> FPr (DECODE2 p l w).
  Proof. intros p l w HF. unfold DECODE2. apply DECODE_k_fp. exact HF. Qed.
  Hint Resolve DECODE1_fp DECODE2_fp : fp.

  Lemma lens_repeat_fp : forall copy len w, FP w -> FPr (lens_repeat copy len w).
  Proof.
    intros copy len [s c r] (F1 & F2 & F3 & F4 & F5). unfold lens_repeat, us, FPr. cbn [w_s w_c w_r wset_s].
    lazymatch goal with |- context [loopZ ?n ?st ?a] => destruct (loopZ n st a) as [[l h] cp] end.
    unfold FP. cbn [w_s w_c w_r]. sacc. repeat split; assumption.
  Qed.
  Hint Resolve lens_repeat_fp : fp.

  Lemma arm_DONE_fp : forall w, FP w -> FPr (arm_DONE w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_DONE. fp. Qed.
  Hint Resolve arm_DONE_fp : fp.
  Lemma arm_LENGTH_fp : forall w, FP w -> FPr (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_LENGTH. fp. Qed.
  Hint Resolve arm_LENGTH_fp : fp.
  Lemma arm_BAD_fp : forall w, FP w -> FPr (arm_BAD w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_BAD. fp. Qed.
  Hint Resolve arm_BAD_fp : fp.
  Lemma arm_LIT_fp : forall w, FP w -> FPr (arm_LIT w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_LIT. fp. Qed.
  Hint Resolve arm_LIT_fp : fp.
  Lemma arm_MATCH_fp : forall iv w, FP w -> FPr (arm_MATCH iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_MATCH. fp. Qed.
  Hint Resolve arm_MATCH_fp : fp.
  Lemma arm_DISTEXT_fp : forall iv w, FP w -> FPr (arm_DISTEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_DISTEXT. fp. Qed.
  Hint Resolve arm_DISTEXT_fp : fp.
  Lemma arm_DIST_fp : forall iv w, FP w -> FPr (arm_DIST iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_DIST. fp. Qed.
  Hint Resolve arm_DIST_fp : fp.
  Lemma arm_LENEXT_fp : forall iv w, FP w -> FPr (arm_LENEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_LENEXT. fp. Qed.
  Hint Resolve arm_LENEXT_fp : fp.
  Lemma arm_LEN_fp : forall iv w, is_mode (w_s w) = LEN -> FP w -> FPr (arm_LEN iv w).
  Proof. intros iv w E (F1 & F2 & F3 & F4 & F5). unfold arm_LEN. fp. Qed.
  Hint Resolve arm_LEN_fp : fp.
  Lemma arm_LEN__fp : forall iv w, FP w -> FPr (arm_LEN_ iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_LEN_, set_mode. eapply FPr_bind_run; [reflexivity|]. apply arm_LEN_fp; [reflexivity|fp_state]. Qed.
  Hint Resolve arm_LEN__fp : fp.
  Lemma codelens_body_fp : forall w, FP w -> FPr (codelens_body w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold codelens_body. fp. Qed.
  Hint Resolve codelens_body_fp : fp.
  Lemma codelens_while_fp : forall k w, FP w -> FPr (codelens_while k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [codelens_while]; fp. Qed.
  Hint Resolve codelens_while_fp : fp.
  Lemma arm_CODELENS_fp : forall iv flush w, FP w -> FPr (arm_CODELENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_CODELENS. fp. Qed.
  Hint Resolve arm_CODELENS_fp : fp.
  Lemma lenlens_while1_fp : forall k w, FP w -> FPr (lenlens_while1 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [lenlens_while1]; fp. Qed.
  Hint Resolve lenlens_while1_fp : fp.
  Lemma lenlens_while2_fp : forall k w, FP w -> FPr (lenlens_while2 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [lenlens_while2]; fp. Qed.
  Hint Resolve lenlens_while2_fp : fp.
  Lemma arm_LENLENS_fp : forall iv flush w, FP w -> FPr (arm_LENLENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_LENLENS. fp. Qed.
  Hint Resolve arm_LENLENS_fp : fp.
  Lemma arm_TABLE_fp : forall iv flush w, FP w -> FPr (arm_TABLE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TABLE. fp. Qed.
  Hint Resolve arm_TABLE_fp : fp.
  Lemma arm_COPY_fp : forall w, FP w -> FPr (arm_COPY w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COPY. fp. Qed.
  Hint Resolve arm_COPY_fp : fp.
  Lemma arm_COPY__fp : forall w, FP w -> FPr (arm_COPY_ w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COPY_. fp. Qed.
  Hint Resolve arm_COPY__fp : fp.
  Lemma arm_STORED_fp : forall iv flush w, FP w -> FPr (arm_STORED iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_STORED. fp. Qed.
  Hint Resolve arm_STORED_fp : fp.
  Lemma arm_TYPEDO_fp : forall iv flush w, FP w -> FPr (arm_TYPEDO iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TYPEDO. fp. Qed.
  Hint Resolve arm_TYPEDO_fp : fp.
  Lemma arm_TYPE_fp : forall iv flush w, FP w -> FPr (arm_TYPE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TYPE. fp. Qed.
  Hint Resolve arm_TYPE_fp : fp.
  Lemma arm_DICT_fp : forall iv flush w, FP w -> FPr (arm_DICT iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_DICT. fp. Qed.
  Hint Resolve arm_DICT_fp : fp.
  Lemma arm_DICTID_fp : forall iv flush w, FP w -> FPr (arm_DICTID iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_DICTID. fp. Qed.
  Hint Resolve arm_DICTID_fp : fp.
  Lemma arm_HCRC_fp : forall w, FP w -> FPr (arm_HCRC w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_HCRC. fp. Qed.
  Hint Resolve arm_HCRC_fp : fp.
  Lemma name_like_fp : forall fl w, FP w -> FPr (name_like fl w).
  Proof. intros fl w (F1 & F2 & F3 & F4 & F5). unfold name_like. fp. Qed.
  Hint Resolve name_like_fp : fp.
  Lemma arm_COMMENT_fp : forall w, FP w -> FPr (arm_COMMENT w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COMMENT. fp. Qed.
  Hint Resolve arm_COMMENT_fp : fp.
  Lemma arm_NAME_fp : forall w, FP w -> FPr (arm_NAME w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_NAME. fp. Qed.
  Hint Resolve arm_NAME_fp : fp.
  Lemma arm_EXTRA_fp : forall w, FP w -> FPr (arm_EXTRA w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_EXTRA. fp. Qed.
  Hint Resolve arm_EXTRA_fp : fp.
  Lemma arm_EXLEN_fp : forall w, FP w -> FPr (arm_EXLEN w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_EXLEN. fp. Qed.
  Hint Resolve arm_EXLEN_fp : fp.
  Lemma arm_OS_fp : forall w, FP w -> FPr (arm_OS w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_OS. fp. Qed.
  Hint Resolve arm_OS_fp : fp.
  Lemma arm_TIME_fp : forall w, FP w -> FPr (arm_TIME w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_TIME. fp. Qed.
  Hint Resolve arm_TIME_fp : fp.
  Lemma arm_FLAGS_fp : forall w, FP w -> FPr (arm_FLAGS w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_FLAGS. fp. Qed.
  Hint Resolve arm_FLAGS_fp : fp.
  Lemma arm_HEAD_fp : forall iv w, FP w -> FPr (arm_HEAD iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_HEAD. fp. Qed.
  Hint Resolve arm_HEAD_fp : fp.
End Frame.

Section FrameB.
  Variable NO : Z.
Variable TOT0 : Z.

  Definition cmodes (m : Z) : Prop := m = CHECK \/ m = LENGTH \/ m = DONE \/ m = BAD.
  Definition FPB (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ ic_total_out (w_c w) = wrap64 (TOT0 + ir_put (w_r w)) /\ ir_out (w_r w) = ir_left (w_r w)
    /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC /\ cmodes (is_mode (w_s w)).
  Definition FPBr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FPB w | ALeave w => FPB w | ARet rc w => FPB w /\ RETOK rc w end.

  Section Rules.
    Context {A B : Type}.
    Lemma FPBr_bind : forall (m : AM A) (f : A -> AM B) w,
      FPBr (m w) -> (forall a w', FPB w' -> FPBr (f a w')) -> FPBr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FPBr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FPBr (f a w') -> FPBr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Ltac fpb_state :=
    first [ assumption
          | unfold FPB; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end
                  | (unfold cmodes; first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]) ] ].
  Create HintDb fpb discriminated.
  Ltac fpb_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FPB w -> _ => intros ? ? (?&?&?&?&?&?)
    | |- FPBr (ARun _ _) => unfold FPBr; fpb_state
    | |- FPBr (ALeave _) => unfold FPBr; fpb_state
    | |- FPBr (abind (gs _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (gr _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (gc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind aget _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (BITS _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind HOLD _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (us _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (uc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (ur _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind _ _ _) => apply FPBr_bind; [|]
    | |- FPBr ((if ?b then _ else _) _) => destruct b
    | |- FPBr (if ?b then _ else _) => destruct b
    | |- FPBr ((match ?x with _ => _ end) _) => destruct x
    | |- FPBr (match ?x with _ => _ end) => destruct x
    | |- FPBr _ =>
        first [ solve [eauto 3 with fpb nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fpb := repeat fpb_step.
  Hint Extern 1 (FPB _) => fpb_state : fpb.

  Lemma NEEDBITS_k_fpb : forall k n w, FPB w -> FPBr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3 & F4 & F5 & F6); cbn [NEEDBITS_k]; fpb. Qed.
  Lemma NEEDBITS_fpb : forall n w, FPB w -> FPBr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fpb. exact HF. Qed.
  Hint Resolve NEEDBITS_fpb : fpb.
  Lemma arm_DONE_fpb : forall w, FPB w -> FPBr (arm_DONE w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_DONE. fpb. Qed.
  Hint Resolve arm_DONE_fpb : fpb.
  Lemma arm_LENGTH_fpb : forall w, FPB w -> FPBr (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_LENGTH. fpb. Qed.
  Hint Resolve arm_LENGTH_fpb : fpb.
  Lemma arm_BAD_fpb : forall w, FPB w -> FPBr (arm_BAD w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_BAD. fpb. Qed.
  Hint Resolve arm_BAD_fpb : fpb.
End FrameB.

Ltac fpb_state :=
  first [ assumption
        | unfold FPB; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
          repeat match goal with |- _ /\ _ => split end;
          first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end
                | (unfold cmodes; first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]) ] ].
Local Hint Extern 1 (FPB _ _ _) => fpb_state : fpb.
Local Hint Resolve NEEDBITS_fpb arm_DONE_fpb arm_LENGTH_fpb arm_BAD_fpb : fpb.
Ltac fpb_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- forall a w, FPB _ _ w -> _ => intros ? ? (?&?&?&?&?&?)
  | |- FPBr _ _ (ARun _ _) => unfold FPBr; fpb_state
  | |- FPBr _ _ (ALeave _) => unfold FPBr; fpb_state
  | |- FPBr _ _ (abind (gs _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (gr _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (gc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind aget _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (BITS _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind HOLD _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (us _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (uc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (ur _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind _ _ _) => apply FPBr_bind; [|]
  | |- FPBr _ _ ((if ?b then _ else _) _) => destruct b
  | |- FPBr _ _ (if ?b then _ else _) => destruct b
  | |- FPBr _ _ ((match ?x with _ => _ end) _) => destruct x
  | |- FPBr _ _ (match ?x with _ => _ end) => destruct x
  | |- FPBr _ _ _ =>
      first [ solve [eauto 3 with fpb nocore]
            | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                            set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                            PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
  end.
Ltac fpb := repeat fpb_step.

Section BK.
  Variable NO : Z.
Variable TOT0 : Z.

  Definition caseA (w : iw) : Prop := ic_total_out (w_c w) = TOT0 /\ ir_out (w_r w) = NO.
  Definition caseB (w : iw) : Prop :=
    ic_total_out (w_c w) = wrap64 (TOT0 + ir_put (w_r w)) /\ ir_out (w_r w) = ir_left (w_r w) /\ cmodes (is_mode (w_s w)).
  Definition BK (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC /\ (caseA w \/ caseB w).
  Definition BKr {A} (res : ares A) : Prop :=
    match res with ARun _ w => BK w | ALeave w => BK w | ARet rc w => BK w /\ RETOK rc w end.

  Lemma FP_BK : forall w, FP NO TOT0 NO w -> BK w.
  Proof. intros w (F1 & F2 & F3 & F4 & F5). split; [exact F1|]. split; [exact F4|]. split; [exact F5|]. left. exact (conj F2 F3). Qed.
  Lemma FPr_BKr : forall {A} (res : ares A), FPr NO TOT0 NO res -> BKr res.
  Proof. intros A [a w|w|rc w]; cbn [FPr BKr]; [apply FP_BK | apply FP_BK | intros [H1 H2]; split; [apply FP_BK; exact H1 | exact H2]]. Qed.

  Lemma FPB_BK : forall w, FPB NO TOT0 w -> BK w.
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). split; [exact F1|]. split; [exact F4|]. split; [exact F5|]. right. exact (conj F2 (conj F3 F6)). Qed.
  Lemma FPBr_BKr : forall {A} (res : ares A), FPBr NO TOT0 res -> BKr res.
  Proof. intros A [a w|w|rc w]; cbn [FPBr BKr]; [apply FPB_BK | apply FPB_BK | intros [H1 H2]; split; [apply FPB_BK; exact H1 | exact H2]]. Qed.
  Lemma BK_FPA : forall w, BK w -> caseA w -> FP NO TOT0 NO w.
  Proof. intros w (B1 & B2 & B3 & _) [A1 A2]. exact (conj B1 (conj A1 (conj A2 (conj B2 B3)))). Qed.
  Lemma BK_FPB : forall w, BK w -> caseB w -> FPB NO TOT0 w.
  Proof. intros w (B1 & B2 & B3 & _) (C1 & C2 & C3). exact (conj B1 (conj C1 (conj C2 (conj B2 (conj B3 C3))))). Qed.

  Ltac brun := aflat; unfold abind at 1; first [rewrite aret_eq | rewrite gs_eq | rewrite gr_eq | rewrite us_eq | rewrite uc_eq | rewrite ur_eq | idtac];
               cbv beta iota.

  Section Dispatch.
    Variable flush : Z.

    Lemma arm_CHECK_bk : forall s c r, WINV (mkW s c r) -> is_mode s = CHECK -> BK (mkW s c r) -> BKr (arm_CHECK (mkW s c r)).
    Proof.
      intros s c r HW E HB. pose proof HB as (B1 & B2 & B3 & HAB). cbn [w_s w_c w_r] in *.
      unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (HC & HR & _). regs_open HR.
      unfold arm_CHECK. brun.
      destruct (negb (is_wrap s =? 0)) eqn:EW.
      2:{
          brun. destruct HAB as [[A1 A2]|HCB].
          - apply FPr_BKr. unfold set_mode. aflat. eapply FPr_bind_run; [reflexivity|]. apply arm_LENGTH_fp.
            unfold FP. cbn [w_s w_c w_r wset_s]. sacc. repeat split; first [exact B1 | exact A1 | exact A2 | discriminate].
          - apply FPBr_BKr. unfold set_mode. aflat. eapply FPBr_bind_run; [reflexivity|]. apply arm_LENGTH_fpb.
            destruct HCB as (C1 & C2 & C3). unfold FPB. cbn [w_s w_c w_r wset_s]. sacc. repeat split; first [exact B1 | exact C1 | exact C2 | discriminate | right; left; reflexivity]. }
      aflat. unfold abind at 1.
      destruct (NEEDBITS_spec c 32 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & _)|(r1 & EQ & HR1 & HP1 & _)]; rewrite EQ;
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _).
      2:{ cbn [BKr]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
          destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; [left | right]; unfold caseA, caseB; cbn [w_s w_c w_r]; rewrite ?Eo1, ?Ep1, ?El1.
          - exact (conj A1 A2).
          - exact (conj C1 (conj C2 C3)). }
      cbv beta iota. pose proof HR1 as (_ & _ & _ & RP1 & RL1 & RPL1 & _).
      assert (Etot : wrap64 (ic_total_out c + wrap32 (ir_out r1 - ir_left r1)) = wrap64 (TOT0 + ir_put r1)).
      { destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; cbn [w_s w_c w_r] in *.
        - rewrite Eo1, El1, A2, A1, <- B1, <- RPL, Ep1. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity.
        - rewrite Eo1, El1, C2, C1, Ep1. replace (ir_left r - ir_left r) with 0 by lia. change (wrap32 0) with 0. rewrite Z.add_0_r.
          rewrite wrap64_mod, wrap64_mod, Z.mod_mod by lia. reflexivity. }
      brun. brun. brun. brun. brun. sacc.
      set (OUT := wrap32 (ir_out r1 - ir_left r1)) in *.

      destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (OUT =? 0)).
      1: brun; unfold set_adler_check; brun; brun.
      2: brun.
      all: brun; sacc.
      all: match goal with |- BKr (?p ?w9) =>
             assert (HB9 : FPB NO TOT0 w9)
               by (unfold FPB; cbn [w_s w_c w_r]; sacc; rewrite Etot; repeat split; first [exact B1 | reflexivity | rewrite E; discriminate | left; exact E]);
             apply FPBr_BKr; destruct HB9 as (?&?&?&?&?&?); fpb end.
    Qed.

    Theorem dispatch_bk : forall s c r, WINV (mkW s c r) -> BK (mkW s c r) -> BKr (dispatch ivar_ref flush (mkW s c r)).
    Proof.
      intros s c r HW HB. pose proof HB as (B1 & B2 & B3 & HAB). cbn [w_s w_c w_r] in B1, B2, B3.
      unfold dispatch. unfold abind. rewrite gs_eq. cbv zeta.

      Ltac tryA HAB lem := lazymatch goal with |- BKr ((if is_mode ?s =? ?M then _ else _) _) =>
        destruct (Z.eqb_spec (is_mode s) M) as [E|?NE];
        [ destruct HAB as [HA|(_ & _ & HM)];
          [ apply FPr_BKr; apply lem; try exact E; apply BK_FPA; assumption
          | exfalso; unfold cmodes in HM; cbn [w_s w_c w_r] in HM; rewrite E in HM; destruct HM as [X|[X|[X|X]]]; discriminate X ]
        | ] end.

      Ltac tryAB HAB lemA lemB := lazymatch goal with |- BKr ((if is_mode ?s =? ?M then _ else _) _) =>
        destruct (Z.eqb_spec (is_mode s) M) as [E|?NE];
        [ destruct HAB as [HA|HCB];
          [ apply FPr_BKr; apply lemA; apply BK_FPA; assumption
          | apply FPBr_BKr; apply lemB; apply BK_FPB; assumption ]
        | ] end.
      tryA HAB (arm_HEAD_fp NO TOT0 NO ivar_ref). tryA HAB (arm_FLAGS_fp NO TOT0 NO). tryA HAB (arm_TIME_fp NO TOT0 NO). tryA HAB (arm_OS_fp NO TOT0 NO).
      tryA HAB (arm_EXLEN_fp NO TOT0 NO). tryA HAB (arm_EXTRA_fp NO TOT0 NO). tryA HAB (arm_NAME_fp NO TOT0 NO). tryA HAB (arm_COMMENT_fp NO TOT0 NO).
      tryA HAB (arm_HCRC_fp NO TOT0 NO). tryA HAB (arm_DICTID_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_DICT_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_TYPE_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_TYPEDO_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_STORED_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_COPY__fp NO TOT0 NO). tryA HAB (arm_COPY_fp NO TOT0 NO). tryA HAB (arm_TABLE_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_LENLENS_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_CODELENS_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_LEN__fp NO TOT0 NO ivar_ref). tryA HAB (arm_LEN_fp NO TOT0 NO ivar_ref). tryA HAB (arm_LENEXT_fp NO TOT0 NO ivar_ref).
      tryA HAB (arm_DIST_fp NO TOT0 NO ivar_ref). tryA HAB (arm_DISTEXT_fp NO TOT0 NO ivar_ref). tryA HAB (arm_MATCH_fp NO TOT0 NO ivar_ref).
      tryA HAB (arm_LIT_fp NO TOT0 NO).

      destruct (Z.eqb_spec (is_mode s) CHECK) as [E|NEck]; [exact (arm_CHECK_bk s c r HW E HB)|].
      tryAB HAB (arm_LENGTH_fp NO TOT0 NO) (arm_LENGTH_fpb NO TOT0).
      tryAB HAB (arm_DONE_fp NO TOT0 NO) (arm_DONE_fpb NO TOT0).
      tryAB HAB (arm_BAD_fp NO TOT0 NO) (arm_BAD_fpb NO TOT0).

      destruct (Z.eqb_spec (is_mode s) MEM) as [E|NE']; [exfalso; exact (B2 E)|].
      exfalso. unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (_ & _ & HMF & _). unfold MF in HMF.
      repeat match goal with N : is_mode s <> ?K |- _ => rewrite (proj2 (Z.eqb_neq _ _) N) in HMF; clear N end.
      destruct (Z.eqb_spec (is_mode s) SYNC) as [E|NE'']; [exact (B3 E)|].
      rewrite ?(proj2 (Z.eqb_neq _ _) NE'') in HMF. cbn [orb] in HMF. exact HMF.
    Qed.
  End Dispatch.
End BK.

Definition IPOST (zc : ZCall) (p : inflate_state * ZRet) : Prop :=
  let zr := snd p in
  0 <= zlength (zr_output zr) <= zc_avail_out zc
  /\ (zr_rc zr = Z_OK \/ zr_rc zr = Z_STREAM_END ->
      zs_total_out (zr_strm zr) = wrap64 (zs_total_out (zc_strm zc) + zlength (zr_output zr))).

Section Call.
  Variable flush : Z.

  Lemma inf_loop_bk_nat : forall NO TOT0 m w, WINV w -> BK NO TOT0 w -> PHI w < Z.of_nat m ->
    let '(stop, w') := iterZ (Z.of_nat m) (lstep flush) (fun w0 => (SLeave, w0)) w in
    WINV w' /\ BK NO TOT0 w' /\ match stop with SLeave => True | SRet rc => RETOK rc w' end.
  Proof.
    intros NO TOT0. induction m as [|m IH]; intros w HW HB HP.
    { exfalso. pose proof (PHI_nonneg w HW). cbn in HP. lia. }
    rewrite iterZ_step by lia. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
    unfold lstep at 1. destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW ltac:(lia)) as D.
    pose proof (dispatch_bk NO TOT0 flush s c r HW HB) as B.
    destruct (dispatch ivar_ref flush (mkW s c r)) as [u w'|w'|rc w']; cbn [BKr] in B.
    - destruct D as [HW' HP']. apply IH; [exact HW'|exact B|lia].
    - split; [exact D|]. split; [exact B|exact I].
    - split; [exact (proj1 D)|]. exact B.
  Qed.

  Lemma inf_loop_bk : forall NO TOT0 w, WINV w -> BK NO TOT0 w ->
    PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
    let '(stop, w') := inf_loop ivar_ref flush w in
    WINV w' /\ BK NO TOT0 w' /\ match stop with SLeave => True | SRet rc => RETOK rc w' end.
  Proof.
    intros NO TOT0 w HW HB HP. unfold inf_loop. change (fun w0 : iw => _) with (lstep flush) at 1.
    pose proof (PHI_nonneg w HW).
    rewrite <- (Z2Nat.id (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) by lia.
    apply inf_loop_bk_nat; [exact HW|exact HB|]. rewrite Z2Nat.id by lia. exact HP.
  Qed.

  Theorem inflate_m_post : forall s zc ch p,
    INV s -> ZC zc -> ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some p -> IPOST zc p.
  Proof.
    intros s zc ch p HI Hz E. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
    unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
    destruct (Z.eq_dec (is_mode s) MEM) as [EM|NM].
    - rewrite (inf_loop_MEM flush (W0 s zc)) in E; cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      unfold sret in E. cbn [fst] in E. injection E; intros <-. unfold IPOST. cbn [snd W0 w_c zret_of_icall zr_output zr_rc icall_of_zcall ic_outbuf ic_next_out].
      rewrite arr_slice_length. split; [lia|]. intros [X|X]; discriminate X.
    - destruct (WINV_entry' s zc HI Hz) as [HW HP].
      assert (HB : BK (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc)).
      { unfold BK, caseA. cbn [W0 w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out]. unfold arr_make. rewrite arr_len_init.
        split; [reflexivity|]. unfold s_entry.
        assert (NS : is_mode s <> SYNC) by (intros ES; destruct HI as (_ & _ & HM); rewrite ES in HM; exact HM).
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|ET]; sacc; [split; [discriminate|]; split; [discriminate|] | split; [exact NM|]; split; [exact NS|]]; left; split; reflexivity. }
      pose proof (inf_loop_bk (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc) HW HB HP) as L.
      destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [s' c' r']]. destruct L as (HW' & HB' & HR').
      pose proof HW' as HW0. unfold WINV in HW'. cbn [w_s w_c w_r] in HW'. destruct HW' as (_ & HREG & _).
      pose proof HREG as (RN & RH & RNH & RP & RL & RPL & _ & _ & _ & RNO).
      destruct HB' as (B1 & B2 & B3 & HAB). unfold caseA, caseB in HAB. cbn [w_s w_c w_r] in B1, B2, B3, HAB.
      destruct stop as [|rc].
      +
        rewrite (inf_leave_eq hooks_pure) in E. unfold sbind in E.
        assert (TAIL : forall s2 ch',
                  match @sret CH _ (lv_fin flush s2 (c_rest c' r') r') ch' with MRet q => Some (fst q) | _ => None end = Some p -> IPOST zc p).
        { intros s2 ch' X. unfold sret in X. cbn [fst] in X. injection X; intros <-. unfold IPOST, lv_fin. cbv zeta.
          match goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst snd zret_of_icall zr_output zr_rc zr_strm zstrm_of_icall zs_total_out];
            unfold c_rest; sacc; rewrite arr_slice_length.
          all: split; [clear - B1 RPL RP RL; lia|]; intros _.
          all: destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; rewrite ?A1, ?A2, ?C1, ?C2.
          1,3: replace (zc_avail_out zc - ir_left r') with (ir_put r') by (clear - B1 RPL; lia); rewrite wrap32_id by (clear - B1 RPL RP RL RNO; lia);
               rewrite Z.max_r by exact RP; reflexivity.
          all: replace (ir_left r' - ir_left r') with 0 by lia; change (wrap32 0) with 0; rewrite Z.add_0_r; rewrite Z.max_r by exact RP;
               rewrite !wrap64_mod, Z.mod_mod by lia; reflexivity. }
        destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
        * rewrite updatewindow_pure in E. cbn [mbind fst snd] in E.
          destruct (uw_pure (s_rest s' r') _ _ _ ch) as [s2|].
          -- exact (TAIL s2 ch E).
          -- unfold sret in E. injection E; intros <-. unfold IPOST, lv_mem. cbn [fst snd zret_of_icall zr_output zr_rc].
             destruct (lv_pre_fields (s_rest s' r') (c_rest c' r') r') as (_ & _ & _ & _ & F5 & F6). rewrite F5, F6. unfold c_rest. sacc.
             rewrite arr_slice_length. split; [clear - B1 RPL RP RL; lia|]. intros [X|X]; discriminate X.
        * unfold sret at 1 in E. cbn [mbind fst snd] in E. exact (TAIL (s_rest s' r') ch E).
      +
        unfold sret in E. cbn [fst] in E. injection E; intros <-. destruct HR' as [-> Hno].
        cbn [w_c w_r] in Hno. unfold IPOST. cbn [fst snd zret_of_icall zr_output zr_rc]. rewrite Hno, arr_slice_length.
        split; [clear - B1 RPL RP RL; lia|]. intros [X|X]; discriminate X.
  Qed.
End Call.
