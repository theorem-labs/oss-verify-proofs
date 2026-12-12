(*                      (                                   ; the     's choice via                ): SPEED ONLY edition of the
   r2a text J6S/InffastGfastOb.v 5d734b775d0ec51ce7bfd6706b3bc92b (file 13.03 s u, slowest 11.295 s u cold, G04a): ONE tactic
   changed (in dodistG_ob); every statement, definition and other proof unchanged. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateGarbBase InflateGarbFast.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_InffastGfastOb () := KReplay.lz_vm "##?`I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffs00C!s|f6ZIface3arrC47Corelib4Init5Logic8eq_ind_rC!u9r7fset_ob!s~s9!s~$fromK!u$tromptr01C56Stdlib6ZArith6BinInt1Z3su!uGt7x_wsize!s~s4f_opI!xb72ex00!s@:q!s@49Datatypes4bool00!v<=eq!v<xnextK!tc+7Numbers7BinNums1Z!ww?lt!tat5f_len!u_tcopy_op!s~s8!|>$!u#j!#3T%6wrap32!}7|2!wyvout!s|s6f_dist!#68yp!{;=add!tCW3J6S>InffastGfastOb3GOB=!z8&_shapeK!#38:1!s@:q01!uxg?!ux&GarbFast<!#86'!#9;i!t/3;!|#'!t-z:!x5&!t,z5place".
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section GOB.
  Variable x : ffx.
  Variable s : inflate_state.
  Variable ON : Z.

  (* [comment removed for export] *)
  Local Ltac ff_comm' :=
    intros; repeat match goal with f : ffs |- _ => destruct f end;
    cbv beta iota zeta delta [cp1 fdrop fpull fpull2_if fset_in fset_out fset_hold fset_bits fset_len fset_dist fset_op fset_from fset_ob
                             f_in f_out f_hold f_bits f_len f_dist f_op f_from f_ob];
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.

  (* [comment removed for export] *)
  Lemma loopZ_shapeN : forall (step : ffs -> bool * ffs),
    (forall f ob, step (fset_ob f ob) = (fst (step f), fset_ob (snd (step f)) (f_ob (snd (step (fset_ob f ob)))))) ->
    forall k f ob, exists ob1, loopZ (Z.of_nat k) step (fset_ob f ob) = fset_ob (loopZ (Z.of_nat k) step f) ob1.
  Proof.
    intros step Hshape. induction k as [|k IH]; intros f ob.
    - rewrite !loopZ_le0 by lia. exists ob. reflexivity.
    - rewrite !(loopZ_step (Z.of_nat (S k))) by lia. rewrite Hshape. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
      destruct (step f) as [c f1]; cbn [fst snd]. destruct c; [apply IH | eexists; reflexivity].
  Qed.
  Lemma loopZ_shape : forall (step : ffs -> bool * ffs),
    (forall f ob, step (fset_ob f ob) = (fst (step f), fset_ob (snd (step f)) (f_ob (snd (step (fset_ob f ob)))))) ->
    forall n f ob, exists ob1, loopZ n step (fset_ob f ob) = fset_ob (loopZ n step f) ob1.
  Proof.
    intros step Hshape n f ob. destruct (Z.le_gt_cases n 0) as [L|L].
    - rewrite !loopZ_le0 by lia. exists ob. reflexivity.
    - rewrite <- (Z2Nat.id n) by lia. apply loopZ_shapeN. exact Hshape.
  Qed.
  Lemma loop_okN_ob : forall (step : ffs -> bool * ffs) (ok : ffs -> bool),
    (forall f ob, step (fset_ob f ob) = (fst (step f), fset_ob (snd (step f)) (f_ob (snd (step (fset_ob f ob)))))) ->
    (forall f ob, ok (fset_ob f ob) = ok f) ->
    forall k f ob, loop_okN k step ok (fset_ob f ob) = loop_okN k step ok f.
  Proof.
    intros step ok Hshape Hok. induction k as [|k IH]; intros f ob; [reflexivity|].
    cbn [loop_okN]. rewrite Hok, Hshape. destruct (step f) as [c f1]; cbn [fst snd]. destruct c; [| reflexivity]. rewrite IH. reflexivity.
  Qed.

  Lemma copy_op_step_shape : forall f ob, copy_op_step x (fset_ob f ob) = (fst (copy_op_step x f), fset_ob (snd (copy_op_step x f)) (f_ob (snd (copy_op_step x (fset_ob f ob))))).
  Proof. intros f ob. unfold copy_op_step. rewrite cp1_shape. ff_comm'. Qed.
  Lemma copy_do3_step_shape : forall f ob, copy_do3_step x (fset_ob f ob) = (fst (copy_do3_step x f), fset_ob (snd (copy_do3_step x f)) (f_ob (snd (copy_do3_step x (fset_ob f ob))))).
  Proof. intros f ob. unfold copy_do3_step. rewrite cp3_shape. ff_comm'. Qed.
  Lemma copy_while3_step_shape : forall f ob, copy_while3_step x (fset_ob f ob) = (fst (copy_while3_step x f), fset_ob (snd (copy_while3_step x f)) (f_ob (snd (copy_while3_step x (fset_ob f ob))))).
  Proof. intros f ob. unfold copy_while3_step. rewrite f_len_ob. destruct (2 <? f_len f); [rewrite cp3_shape|]; ff_comm'. Qed.
  Lemma copy_opG_ob : forall f ob, copy_opG x ON (fset_ob f ob) = copy_opG x ON f.
  Proof. intros f ob. unfold copy_opG, loopZ_ok. rewrite f_op_ob. apply loop_okN_ob; [apply copy_op_step_shape | apply cp1_ok_ob]. Qed.
  Lemma ok3_ob : forall f ob, ok3 x ON (fset_ob f ob) = ok3 x ON f.
  Proof. intros [fi fo fh fb fl fd fop ffr fob] ob. unfold ok3, cp1_ok, cp1. cbn [f_ob f_out f_from fset_ob fset_out fset_from f_in f_hold f_bits f_len f_dist f_op]. reflexivity. Qed.
  Lemma copy_do3G_ob : forall f ob, copy_do3G x ON (fset_ob f ob) = copy_do3G x ON f.
  Proof. intros f ob. unfold copy_do3G, loopZ_ok. rewrite f_len_ob. apply loop_okN_ob; [apply copy_do3_step_shape | apply ok3_ob]. Qed.
  Lemma copy_while3G_ob : forall f ob, copy_while3G x ON (fset_ob f ob) = copy_while3G x ON f.
  Proof.
    intros f ob. unfold copy_while3G, loopZ_ok. rewrite f_len_ob. apply loop_okN_ob; [apply copy_while3_step_shape |].
    intros g ob'. rewrite f_len_ob, ok3_ob. reflexivity.
  Qed.
  Lemma copy_tailG_ob : forall f ob, copy_tailG x ON (fset_ob f ob) = copy_tailG x ON f.
  Proof. intros f ob. unfold copy_tailG. rewrite f_len_ob, cp1_ok_ob, cp1_shape, f_len_ob, cp1_ok_ob. reflexivity. Qed.

  (* [comment removed for export] *)
  Lemma copy_op_shape : forall f ob, exists ob1, copy_op x (fset_ob f ob) = fset_ob (copy_op x f) ob1.
  Proof.
    intros f ob. unfold copy_op. rewrite f_op_ob.
    change (fun f0 : ffs => let f1 := cp1 x f0 in let f2 := fset_op f1 (wrap32 (f_op f1 - 1)) in (negb (f_op f2 =? 0), f2)) with (copy_op_step x).
    apply loopZ_shape. apply copy_op_step_shape.
  Qed.
  Lemma copy_while3_shape : forall f ob, exists ob1, copy_while3 x (fset_ob f ob) = fset_ob (copy_while3 x f) ob1.
  Proof.
    intros f ob. unfold copy_while3. rewrite f_len_ob.
    change (fun f0 : ffs => if 2 <? f_len f0 then let f1 := cp1 x (cp1 x (cp1 x f0)) in (true, fset_len f1 (wrap32 (f_len f1 - 3))) else (false, f0)) with (copy_while3_step x).
    apply loopZ_shape. apply copy_while3_step_shape.
  Qed.
  Lemma copy_do3_shape : forall f ob, exists ob1, copy_do3 x (fset_ob f ob) = fset_ob (copy_do3 x f) ob1.
  Proof.
    intros f ob. unfold copy_do3. rewrite f_len_ob.
    change (fun f0 : ffs => let f1 := cp1 x (cp1 x (cp1 x f0)) in let f2 := fset_len f1 (wrap32 (f_len f1 - 3)) in (2 <? f_len f2, f2)) with (copy_do3_step x).
    apply loopZ_shape. apply copy_do3_step_shape.
  Qed.
  Local Ltac fobn' :=
    cbn -[copy_op copy_while3 copy_do3 copy_tail cp1 place wrap32 zmask Z.sub Z.add Z.ltb Z.eqb Z.leb Z.land Z.shiftr Z.mul copy_opG] in *;
    repeat first [ rewrite !fdrop_ob in * | rewrite !fpull_ob in * | rewrite !fpull2_if_ob in * | rewrite !fset_dist_ob in *
                 | rewrite !fset_len_ob in * | rewrite !fset_op_ob in * | rewrite !fset_from_ob in *
                 | rewrite !f_in_ob in * | rewrite !f_out_ob in * | rewrite !f_hold_ob in * | rewrite !f_bits_ob in *
                 | rewrite !f_len_ob in * | rewrite !f_dist_ob in * | rewrite !f_op_ob in * | rewrite !f_from_ob in * | rewrite !copy_opG_ob in * ].
  Lemma placeG_ob : forall f ob, placeG x ON (fset_ob f ob) = placeG x ON f.
  Proof.
    intros f ob. unfold placeG. fobn'.
    destruct (x_wnext x =? 0); [reflexivity|]. destruct (x_wnext x <? f_op f); [| reflexivity].
    destruct (_ <? f_len f); [| reflexivity]. f_equal.
    edestruct (copy_op_shape) as [ob1 E]; rewrite E. fobn'. reflexivity.
  Qed.
  Lemma place_shape : forall f ob, exists ob1, place x (fset_ob f ob) = fset_ob (place x f) ob1.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InffastGfastOb ()) [] "#$v@p%1p%2p%3p%4p%5p'2g0000S10g001FS11g002US12Q!s9$33S13g004KS14f1g005eS15g007?S16g007\S17p,1xO1g0094S18f1O1O2O1S19O2S1:f0O2S1;!sx%:IS1<Q11Q!t9$:cS1=!s?%;=S1>!s1&]g00<:S1?!t#+=RS1@O2S1AQ!sL'>0S1BQ18f3!sH$>MS1Cf3O1O2S1DQ14g00?cS1Ep,1xg00A;S1F!u9$BTS1GQ16Q!sV%!si&!u$%HO2O2S1Ig00CfS1JQ!u[$E@S1KQ1I!t7$FVS1L!s3$O2O1O2f1n010!s#$2!vk%M!tr%Q1BQ!u9'!t3+S1N!sD-!tU%!sA$!sQ+!tW%OQ!uD,P!sv7CQ!uQ%Q1Fg00GmS1QQ14Q13f3f!u:$RQ15!u5%IEQ!wj'!t4-S1S!uq0TO2Q1OO2S1UQ!v>1O!sG%V!v:%WO1S1XO2!t<$!tQ'Q!tL&W!tC$@!t-%Y!t<-!sy'X!u^0!sx%ZQ!w/$Q1KQ1ZO1Q1L!s-$!sG%Q1Y!v~-100Q1U!s73!v<%D!t`24Q!uz'!wM5O1S1[O2S1\Q!xb']!tT-]!tT&]!tT,\!tC1S1^!s701!s41Q13!te'A!tn<f3!tm'7!tm4O2S1_!tj$S1`O2S1a!tm-a!tm&a!tm,_!v29!z'+!yZC!x/%f3Q1TO2S1b!xy&cQ!xe'dO1S1e!xe:d!xe/f!xe6e!xe6g!uH-g!uH&g!uH,f!uH3c!xeJf3Q!xJ%h!v^&iO2S1j!t<-j!t<&j!t<,h!t'1!xJ?!#4~$kO3i203ob1pB0120O2i211f!s3$1Q12!tj$3Q14f1!xT'!|~$!#5s'lO2S1m!ss%n!sT$!#5n%Q1=!s5$!yUB3Q1_!~H%o!{&+p!u[-p!u[&p!u[,o!{&3q!y>Wf!~q%S1r!y3+sO1S1t!y3:s!y3/u!y36t!y36v!u@-v!u@&v!u@,u!xz3r!s73!}UBkO3!w~'!wy?!#3>,!x#+wO2S1x!x#%y!x#@!v}X!tQ$bf2!#75'z!w,+{O1S1|!w,:{!w,/}!w,6|!w,6~!w,-~!w,&~!w,,}!vt3z!yX220Q1M!w0]FQ1:!#9c+1!w/121O2f0O2!|&Qf1O2S22!uN,22!uN%22!uN'S23!{r10!#6/-20!}$>h!}$$24!}$'25!t7-5!t7&5!v_+24!#3]I0!vHFxQ!v0Y!sf$`f2!u#%6!u#-6!u#&6O!#3%;27!v8923!uS10!uS20!xuOQQ1m!#AC+!xu$!#AC-28O2S29!}$$2:!us?!t|/!}$Jf1!|m'2;O1S2<!|m92;!|m-2=!|m52<!|m52>!w3->!w3&>!y4,=!vQ1!#Dx/!#;$:3Q1i!x:'?!t,-?!t,&?!z;<S2@!}`_29!}`128!wc%A!zRE!w]M2!sy$B!wJ:2!wJ/C!wJ6B!wJ6D!vC-D!vC&D!vC,C!w:33Q1cf2O2!s>2!v[V!}C%>!v58f1!uw-8f4!uu$f4!uQ%E!x_2FQ14f4!#D[54!u>'S2F!wd,4!sC0S2GO2S2Hf3!v-%I!v--I!v-&!#L;'Q13Q2Ff3O2S2J!zL9!#LC0!u$&K!sD-!}~'4!}~4L!uZ-M!}NA3!#Ej+4!#Av/!ui+Q2LO2S2N!un12L!v/'O!ug'PO1S2Q!yi:P!yi/R!yi6Q!yi6S!va-S!va&S!tf,R!yi52N!vr%T!vr8!x_B?!x_8UQ!xG%V!u^'W!td-W!td&W!xG0U!tS%X!#7P>!{>33!zn2!tz02HO2S2Y!tG-Y!tG&Y!v,,F!uj9!yI'!xxB2OO2S2ZO1S2[!x2:Z!x2/\!x26[!x26!#OU,2!#OU%2!#OU+2!#OU1Q2N!x$E2VO2S2^!t#-^!t#&^!t#,U!wCMf0O2!#3\+f!#32&2!#32$!xE&!#3h?!yk55!#3L5!#@>'S2_!|\,5!sC0S2`O2S2af4!v]%b!u\-b!u\&b!z'0_f4!#6C3!yd/!vU,aO2S2c!sw-c!sw&c!vU,!#R>1!v93g00IbS2d!#@w%!v/32I!ta$Y!s]1!sL4b!sL$c!sL/!vy4!vq56!vq6!#B0,!vn'6!s@0S2eO2S2ff5!vn%!#Rk,2!#Rk%2!#Rk,3!vN/fO2S2h!sW-h!sW&h!sW'!yP5!u6+!u327!u367!u357!s@0S2iO2S2jf6O2!tl&!ti&j!tJ'!#>y,!}e,4f8!t=68!t=58!s@0S2kO2S2lO2S2m!#IV$!#S774f1!v3+!#Dt$L!#Jk&O2S2o!ve1!t_%:!t_6:!t_5:!s@0S2p!w|%q!wK-q!wK&q!wK/S2r!#Pw>Q2m!sh-m!sh&m!t4'sO2!ue%t!ue5f1Q!t&5g00K;S2u!v61!ul59!ul69!ul59!s@0S2v!ul%w!u&-w!u&&w!w-,x!}8%3Q2!#S'$2y!tu'f!to$US2z!|}$tO2O4!u|$nQ2sO2g00KoS2{Q2mf1Q2sO3O6!}673Q2w!#NF$|!tX-|!tX&|!u>+!tG,O2e!{`-2lf7O2!wg$6i221E!sK$2!tr'f0O2i231xn2011000010121123000i241epB2124Q!w-22J!t'$F!}3/f2Q!uc%1oO2O4i251bn0112501!#4x$!sr$5!#B52!vi&}!#8-A!#BR35O!#BR2~!#7r%O2S30!#BRK5!#BR/!#R/,~O2S31!#8t02~!xi&32!#8m%33O1S34!#=F833!#=F,35!#=F434!#=F43!#Qn,3!#Qn%3!#6d+35!#9`431f4O2S37!#FF;!vN&!v>+8!#;x?!we-!#;x+39Q2`O2S3:!uq';!tw-;!tw&;!tw+13Q39!tf%<!#>H>Q!#BW3!x+B3!tK$=O1S3>!w>:=!w>/?!w>6>!w>6@!uE-@!uE&@!w>,?!v{23!#Qz8!vy03:O2S3A!t#-A!t#&A!t#,9!v<?!#:~4P!|8K!{^A6!{^0!#=\3!s9$!|o13BO2S3C!#=~03B!y5'D!#=w%3EO1S3F!w`:E!w`/G!w`6F!w`6H!v_-H!v_&H!v_,G!{x6Cf5!#Br?!yv?DO2S3IO1S3J!u<:I!u</K!u<6J!u<6L!u<-L!u<&L!u<,K!yv3C!#D7@Q2dQ!#Oa$!xy333!uy$=!#D2@3E!sL$I!#D2?!ycJ7!yc0!#B43!s9$!yc2MO!#BS13M!y`'N!#BL$S3OO1S3P!wJ:O!wJ/Q!wJ6P!wJ6R!wJ-R!wJ&R!wJ,Q!yH:!y@;NO2S3SO1S3T!tt:S!tt/U!tt6T!tt6V!tt-V!tt&V!tt,U!y/B1!#G%8Q!#Em/S!#Eg7!s9$!wp2WO!#F-13W!wp'X!#?E$Q!#F{+3X!#G>?Q!#Br/S!#Bl7!s9$!tR2YO!#C313Y!tR'ZO2S3[f!s2$\!t@$!{&E!#GS$!ww6!#ov%!wv&]!wv5!#l'&!wz4!#Rk,3!#Rk%3!#Rk+3]!ypQ!t^+;!vJ0;!vJ5;!vJ4_!t{/;O1Q3_!tu,`O1S3aO2S3b!zn8`!uv/c!zn6a!t<2dO2S3eO2S3f!ux-f!ux&f!ux,c!zt5S3g!#JR?3[!t\/h!xR%i!xR<!uI5f!v:/Q3d!uz%!#{g,3!#{g%3!#{g'!#hi3!tr@QQ3h!t1-S3k!ts%l!tsKf1!te+!#M7,3!#M7%3m!x_,3Q3cf3O2S3n!tpOFQ3k!x}+Q3[O1S3o!x22p!#N<$!u&?23Q!tF00!tF:!{4-3oO!#ZTRQ!}I7<!{i0<O!{i4<!{i4q!{i/<O1Q3q!{i,r!yk/s!~A7Q3r!~B4S3t!#Fv&u!wo-u!wo&u!wo0s!#[XJ3tO2S3!#~A,3!#~A%3!#~A+3s!#>GD!v[<:!v[0!#UF3!s9$!v[2w!v[/:O1Q3w!v[,x!v[/y!v[9xO1S3z!v^4{!#]F6!xn,3e!#f]$!s2$f!#@JAu!sL$v!#]VO!v>8=!v>0=!v>5=!v>4|!v>/=O1Q3|!v>,}!v>,!v;9}!yp6~!#Ga%40!xw,40!xw%40!tb,!#X,-3~O2S4!#[M+Q4!#[N$!s-$!sW%!#>WN!v74>!v70>!v75>!v7342!v7/>O1Q42!v7+43!v7B43!v7544!#_^344!#?FC!uA4?!uA0?!uA5?!uA45!uA/?O1Q45!uA,6!uAC6!uA67O2S48f!s2$9!#6h5!#`C6!uD8A!uD0A!uD5A!uD4:!uD/AO1Q4:!uD,;!uDC!#?H2!s]%<!z8-<!z8&!#7B'f0O2S4=!#=s?48!sh-8!sh&!#d6&4>!#aG%4?!vJ5f1Q!t&6!#aBB!vk8@!vk0@!vk5@!vk4@!vk/@O1Q4@!v4,A!vkCA!vk8B!v%-B!v%&B!sG'S4C!#bF&4C!vx%D!#_\'1!#_\%4?!#bA&49Q4>O2Q2{Q48f1Q4>!#b<<4Bf!tN$E!tN-E!tN&E!v'+!t=,!#b<047!#b<-62E!wQ%6i273ob!s3%7!#bD$!#b?6!#b:83nQ!#@y$!#b:73Q3y!$+B$O4!#b</1!#b<&FQ3lQ3pO2g00MPS4FQ3kf1Q3p!u|%QQ3i!wG-g00O0S4GQ3h!#DZ-!sQ$4Q3\!x=-2{Q3[!#J>,!vs7!#IH73Q3x!w,%HO1S4IO!#P874H!#<H,4J!yT54I!yO6K!x#-K!x#&K!x#,J!#K<F3z!t`03{O2S4!#WS,4!#WS%4!#WS,y!#?y>!y:/3Zf8!y:'!sF$!#hK/!y,N7!st$!#^N/f3!y,&2T!x~=D!#EYQ!#^X,!x3+!#^^,S4MQ2eO2S4N!#=K&O!vI-O!vI&O!vI+13Q4M!#\{A!tR+4NO2S4P!sw-P!sw&P!xC,M!#[^EV!#[^7;!vb$A!#B:@4O!u&$P!#B:O!#[I,!vT-!#[O+2iO2S4Q!#Zw%4!#Y},4!#Y}%4R!vQ/!v1-QO2S4!$,^,4!$,^%4!$,^'!#@vJ!#XL,!ts-!#XR+2kO2S4T!#Wz34T!#?Z?!#Ww,!s}-!#W}+2vO2S4UO2S4V!#:r$WQ!#>>H!#UU,!t$-!#U[3!#U<$!s@/O2S4X!vQ-X!vQ&X!vQ/S4Y!#=7@!#\u,4!#\u%4!#\u%S4Z!#=7&[Q!#=77Y!#=7S!#Ks,!ud-!#Ky+!#z%%4\!te-\!te&\!sL'S4]!#;s']!u\%^!#;s4[!#;s'WQ4Z!#;s%Vf1Q4Z!#;s=\!#7l$_!tN-_!tN&_!tt+!t=,!#;s1U!#5_i<!}{$9!#5_8X!#5_3!#vu%!#5s6!#</:2:Q2AO2Q4FQ29f0Q2A!#<&&1nQ28O2Q4GQ1mf0Q28!s@%FQ1yQ2!uu$FQ1xf0Q21!s@+;!s@,:!s@-4Q13!us%S4`Q1w!wL$f1f0Q1w!sH'4`Q1l!s?-l!s?/9!s?-9!#<}=A!#;:,!#qS$3f!zz&a!z/'!#~\+Q4aO1S4b!ye'cO1S4dQ1CQ!s1%!$Zw34c!#=7&eQ4d!}6,!#^M,4!#^M%4!#^M+4!$ZB9!#=-,4bO2!u11!#>g$!u'+SQ!tu,g!#F1'Q4gO!#KE4hO1S4i!u=$!s1$j!t&0!#@=-!uR0h!uR'jQ4i!uR'!#@7-k!uD$!#@^24k!tO-S4l!#G#,l!w+&lO!#4Z,!#^9,4!#^9%4!#^9+4k!vJ01Q4h!v[<8!vA1!vj/!tZ%nO1S4o!tY$!s1$p!x>4n!uj'pQ4o!tr,!$/$,4!$/$%4!$/$'Q4!#_{1!u$1!u6213!zZ;f2!zP5!$%Y$!u4%rO1S4s!u4$!s1$!$\834r!u4'tQ4s!u4,!#]J,4!#]J%4!#]J+4r!vo8!$&t%!z>0!tp,S!tj2v!zA-v!zA6wO1S4x!u2$!s1$y!zAIw!uG'yQ4x!zA7zO!zA8!#\o-S4{!zA-{!zA&{O!zA-!$0/,4!$0/%4!$0/+4z!zA3w!zA@!vD,?!x68}O1S4~!t\$}O1S50!x64}!u#&50Q4~!tu+5!#[7,5!#[7%5!#[7'Q4}!zDM!#I&3!#6;/g00POS52!t^$4a!#<@$!s5%f2!#BQ2ei282ob!s5$8!#>+$o").
Qed.

  Lemma dodistG_ob : forall k here f ob, dodistG x s ON k here (fset_ob f ob) = dodistG x s ON k here f.
  Proof.
    induction k as [|k IH]; intros here f ob; [reflexivity|].
    rewrite !dodistG_S. cbv zeta. rewrite !dist_pre_ob, !f_out_ob, !f_dist_ob, !fdrop_ob, !f_hold_ob, !IH.
    destruct (negb _); [| reflexivity]. destruct (_ <? _).
    - destruct (_ && _); [reflexivity|]. rewrite !fset_op_ob, !placeG_ob.
      (*               speed (G07): the goal is A && X = A && Y; f_equal closed A = A, then spent 11.9 s u trying reflexivity on
         X = Y before leaving it open; this leaves the same goal X = Y by first-order unification *)
      apply (f_equal (andb _)).
      edestruct (place_shape) as [ob1 E]; rewrite E, copy_while3G_ob. f_equal.
      edestruct (copy_while3_shape) as [ob2 E2]; rewrite E2, copy_tailG_ob. reflexivity.
    - rewrite !fset_from_ob, !copy_do3G_ob. f_equal.
      edestruct (copy_do3_shape) as [ob1 E]; rewrite E, copy_tailG_ob. reflexivity.
  Qed.
  Lemma dolenG_ob : forall k here f ob, dolenG x s ON k here (fset_ob f ob) = dolenG x s ON k here f.
  Proof.
    induction k as [|k IH]; intros here f ob; [reflexivity|].
    rewrite !dolenG_S. cbv zeta. rewrite fdrop_ob, f_out_ob, len_pre_ob, f_hold_ob, dodistG_ob, f_hold_ob, IH. reflexivity.
  Qed.
  Lemma fast_tripG_ob : forall f ob, fast_tripG x s ON (fset_ob f ob) = fast_tripG x s ON f.
  Proof. intros f ob. unfold fast_tripG. rewrite fpull2_if_ob, f_hold_ob, dolenG_ob. reflexivity. Qed.

  Lemma fast_loopN_ob : forall n f ob, FR ON f ob -> fast_loopN x s ON n (fset_ob f ob) = fast_loopN x s ON n f.
  Proof.
    induction n as [|n IH]; intros f ob HF; [reflexivity|].
    cbn [fast_loopN]. rewrite fast_tripG_ob. destruct (fast_tripG x s ON f) eqn:G; [| reflexivity]. cbn [andb].
    destruct (fast_trip_rel x s ON f ob HF ltac:(rewrite fast_tripG_ob; exact G)) as (ob1 & E & HF1). rewrite E.
    destruct (fast_trip x s f) as [f'|f' m g]; cbn [fsmap fsf] in HF1 |- *; [| reflexivity].
    rewrite f_in_ob, f_out_ob. destruct (_ && _); [apply IH; exact HF1 | reflexivity].
  Qed.
End GOB.

(* [comment removed for export] *)
Theorem gfast_ob : forall s c ob r, arr_len ob = arr_len (ic_outbuf c) ->
  (forall i, 0 <= i < ic_next_out c -> arr_get ob i = arr_get (ic_outbuf c) i) ->
  ffG (mkW s (icset_outbuf c ob) r) = ffG (mkW s c r).
Proof.
  intros s c ob r HL HA. unfold ffG. cbn [w_s w_c w_r]. rewrite ffx_of'_ob, ff0_of'_ob, ffuel_ob.
  replace (arr_len (ic_outbuf (icset_outbuf c ob))) with (arr_len (ic_outbuf c)) by (destruct c; cbn; symmetry; exact HL).
  apply fast_loopN_ob. split; [| destruct c; reflexivity]. split; [destruct c; cbn in *; exact HL | destruct c; cbn in *; exact HA].
Qed.
