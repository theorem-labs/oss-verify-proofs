(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarbFast InflateGarb
  InflateInv InflateInvTab InflateInvKit InflateInvFastA InflateInvFastB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateIeq InflateIeqKit InflateIeqArms2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflateIeqFast () := KReplay.lz_vm "#%J\I47Corelib4Init9Datatypes3nat00C!sE;7nat_indI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel;InflateFast3ffx00!t%l<!t%&State=i!s3%_state00!uw,7Numbers7BinNums1Z!tRn!uU2s!t%z5fstep00C!t'w6dodist!yI25Logic4Tru!vl0!sB-2or!s@;eq!tzn!xV03BAD!t$y4TYPEK!u{=1!|C<4negbC56Stdlib6ZArith6BinInt1Z3eq!sC=4land!uFy7code_opK!{p?2!sD=8positive!sKI3!t6@1!#4?;4bool00!v]=ltb!v?l6ZIface6wrap32!tB=sub!|yx5f_out!t%zdrop!t%x9fset_dis!u0y6f_bits!{ly9!{l$!t-}8!t-$val!|2G1!xhzpull!{3=add!w~{!y&~_hol!u-y5zmask!t%yx_beg!#8w<and!#3_x7x_whave!wSyx_saneK!z{ystep02!v4yfset!#;I/!wW26option!}On!#9X%QMSG_invalid!|4$ance_too_far_back!vl~!#3ny9copy_tail!t,x;!t,$while3!|2|nex!#4_x4f_!#<l~_from!yIx7fromptr!yKz7x_wsiz!#4Gx5f_len!u-y!zL$!xAz8!xA$len!x@~tr!#6Sy8!v8$do!}[m!#K}5at!t+y;is_distcode!#8BrI!#8B7codeK!#SE:1K!#SE:1!#:R;3nat02C!s_73not!s?88eq_ind_rK!#NE@2C;!v2j>!w<&IeqFast4Trip5DTAIL!t1~ip4DPRE!uy85proj!#OY<7eqb_neq!tl~ip3okn!t/~ip7followD!#Z473and!#So=2le!sB>t!#J~<pow!zkA1!sb<8eqb_spec!#Uu;7reflect!#anz7codeptr00K!vR<1I!#7M~!#^hm!#47%3arr!#9Pw3ffs01!{$~ip;DPRE_fields!t7~ip:DTAIL_cong!t6~ip6!uG$x!t2~ip=!#f@$_S_dist!|7y5icall!}={5iregs!#g[z7is_m!#>0n!#ha0LEN!t$l?!xM,Arms22CC!t&l:!t&,4SEQX!t#w9chk_guard!t+w3WEQ!x3y4LO!#mom!#63-<!#tH&fas!#FTy7RESTOREK!t+x2iw!#P'm!x</cdtI!#Z9B!~qm4Prog3blk!vEy!#yx11K!#7,~!t+|regs!#qd>prod!#Ab3!sF31!#K,A!ydx;live_length!#50whlen_li!#e;m!u44offset!t-w8!t-$was!t'w:!t'$extra!t,w<!xH'!#q}o!t/-=!t/$dist!t0{!wE%dy!#]Cl!#Ib%7arr!#^Co!#9O0LENLENS!u+xge!#;Uzorder_a!t+y8CODE!v3p!|X4code!zEx3WDW!v4y4SYNC!#Yo77f_equa!#mKl=!uF,Kit:len_or_hyp!#vv;3orb!tj86!#^V$!#X}75Fals!$8X?!#}o+0!t+89!sh$_i!$1Xm!#J=23TVL!t'~VD!zDw2WD!#WEzx!#@J=3sum!$;Iy9fast_tri!#mFx4f_i!#oMx6x_la!$'Jy5x_endK!wU@1!sEA2!#}PC!$7'=mulC4!sC&!}G%HFunctionalExtens!s1$ityIf!s?+_e!s@0!v8l!#ZV1>!yH+!#\q$!wGw7x_inp!$8~y7x_l!$/n{7x_dmask!#Jf<list01I!xN'9micromega:ZM!s1';!y$%!tc$!$E@3!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula07!sh6=Ring!t}+7!sQ'0C!su;5eK!#:M4!u@-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#PE>!uO$1!v6<8B!t\&C!y#@CZ!sT$Checker_sound!sXA=!sX0C!xs<4fi!$HVz:is_lenc!#cF{!t/&!$@r|!#|c&bits!#gex2iw!#pUt5iterZ!#>nyset!$@0|!t,%!x?p!#th0set_in!#<i;6shiftr!sFBl!#Abzob!#=Lz<fast_loop_m!~Mz<ic_data_type!$Rr?3!$RR=e!uym!#N,0;!#N,%go!#O8m!#Tl0is!#Ejp!t+4wrap!#5@|havedic!u6z8is_flags!v=}dmax!u3}tot!yP~_head!u3}w!$U_}is!$@xq!t,5!$OHo!t,5!$GCo!t,0=is_window_blk!yT~!#=$n!t+4!yS}7is_!wD}7is_sane!v8~ack!#78|self!yN}8is_che!u7{9!#Hl$!#u'n!t-4!#s}q!t-06is!#s}o!wB4!#s}p!t,4!#N7}!}l$!#qr{!u3$!$e7o!#6,4!#9F{7!{\%!#6,}wor!~o~!#qxp!}g4!#;R$!t-y3w_c!t$|r!t$|!w4z6wset!u,{;ic_avail!#lMn!yC3!#U`r!t-6!#Am~r!t+~7ir!v:~>icset!xO~tate=!t3%next!t2|?!u?/!%#fn!vM7!u@$!t3|6ir_p!t'{7ir_lef!t+~!#IZ~r!#=e}<!#5?'!xH|8ic!#uDq!t,0:ic!|s~!#8Z%!{b~!{b&!t'|9ic_outbuf!t-{set!$T3}9!#4+$msg!{h|set!vA~te5ir!z\|6ir_r!#P1z!#9V%!#il'".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma loopZ_lock2 : forall {A} (R : A -> A -> Prop) (step1 step2 : A -> bool * A) n a1 a2,
  R a1 a2 ->
  (forall a1 a2, R a1 a2 -> fst (step1 a1) = fst (step2 a2) /\ R (snd (step1 a1)) (snd (step2 a2))) ->
  R (loopZ n step1 a1) (loopZ n step2 a2).
Proof.
  intros A R step1 step2 n. enough (G : forall k a1 a2, R a1 a2 ->
    (forall a1 a2, R a1 a2 -> fst (step1 a1) = fst (step2 a2) /\ R (snd (step1 a1)) (snd (step2 a2))) ->
    R (loopZ (Z.of_nat k) step1 a1) (loopZ (Z.of_nat k) step2 a2)).
  { intros a1 a2 H HS. destruct (Z.le_gt_cases n 0).
    - rewrite !loopZ_le0 by lia. exact H.
    - rewrite <- (Z2Nat.id n) by lia. apply G; assumption. }
  induction k as [|k IH]; intros a1 a2 H HS.
  - rewrite !loopZ_le0 by lia. exact H.
  - rewrite !(loopZ_step (Z.of_nat (S k))) by lia. destruct (HS a1 a2 H) as [E HR].
    destruct (step1 a1) as [c1 b1]; destruct (step2 a2) as [c2 b2]. cbn [fst snd] in E, HR. subst c2.
    replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia.
    destruct c1; [apply IH; [exact HR | exact HS] | exact HR].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Win.
  Variables (x1 x2 : ffx).
  Hypothesis Xin : x_input x2 = x_input x1.

  Lemma cp1_out : forall f j, f_from f = FOut j -> cp1 x2 f = cp1 x1 f.
  Proof. intros [i o h b l d op fr ob] j E. cbn in E. subst fr. reflexivity. Qed.

  Lemma cp1_win : forall f j, f_from f = FWin j -> arr_get (x_window x2) j = arr_get (x_window x1) j -> cp1 x2 f = cp1 x1 f.
  Proof. intros [i o h b l d op fr ob] j E W. cbn in E. subst fr. unfold cp1. cbn [f_from]. rewrite W. reflexivity. Qed.

  Lemma cpn_out : forall n f j, f_from f = FOut j -> cpn x2 n f = cpn x1 n f.
  Proof.
    induction n as [|n IH]; intros f j E; [reflexivity|]. cbn [cpn].
    rewrite (cp1_out f j E). apply (IH _ (j + 1)). destruct f as [i o h b l d op fr ob]; cbn in E |- *. subst fr. reflexivity.
  Qed.

  Lemma cpn_win : forall n f j, f_from f = FWin j ->
    (forall k, j <= k < j + Z.of_nat n -> arr_get (x_window x2) k = arr_get (x_window x1) k) ->
    cpn x2 n f = cpn x1 n f.
  Proof.
    induction n as [|n IH]; intros f j E W; [reflexivity|]. cbn [cpn].
    rewrite (cp1_win f j E) by (apply W; lia). apply (IH _ (j + 1)).
    - destruct f as [i o h b l d op fr ob]; cbn in E |- *. subst fr. reflexivity.
    - intros k Hk. apply W. lia.
  Qed.

  Lemma fpull_x : forall f, fpull x2 f = fpull x1 f.
  Proof. intros f. unfold fpull. rewrite Xin. reflexivity. Qed.
  Lemma fpull2_if_x : forall f, fpull2_if x2 f = fpull2_if x1 f.
  Proof. intros f. unfold fpull2_if. rewrite !fpull_x. reflexivity. Qed.

  (* [comment removed for export] *)
  Lemma copy_op_win : forall f j, 1 <= f_op f < 2 ^ 32 -> f_from f = FWin j ->
    (forall k, j <= k < j + f_op f -> arr_get (x_window x2) k = arr_get (x_window x1) k) ->
    copy_op x2 f = copy_op x1 f.
  Proof.
    intros f j Hop E W. rewrite !copy_op_eq by exact Hop. f_equal. apply (cpn_win _ _ j E). intros k Hk. apply W. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma w3tail_win : forall f j, 0 <= f_len f < 2 ^ 32 -> f_from f = FWin j ->
    (forall k, j <= k < j + f_len f -> arr_get (x_window x2) k = arr_get (x_window x1) k) ->
    copy_tail x2 (copy_while3 x2 f) = copy_tail x1 (copy_while3 x1 f).
  Proof.
    intros f j Hl E W. rewrite !copy_w3_tail by exact Hl. f_equal. apply (cpn_win _ _ j E). intros k Hk. apply W. lia.
  Qed.
  Lemma w3tail_out : forall f j, 0 <= f_len f < 2 ^ 32 -> f_from f = FOut j ->
    copy_tail x2 (copy_while3 x2 f) = copy_tail x1 (copy_while3 x1 f).
  Proof. intros f j Hl E. rewrite !copy_w3_tail by exact Hl. f_equal. apply (cpn_out _ _ j E). Qed.

  (* [comment removed for export] *)
  Lemma from_cp1_out : forall x f j, f_from f = FOut j -> f_from (cp1 x f) = FOut (j + 1).
  Proof. intros x [i o h b l d op fr ob] j E. cbn in E |- *. subst fr. reflexivity. Qed.

  Lemma d3tail_out : forall f j, f_from f = FOut j ->
    copy_tail x2 (copy_do3 x2 f) = copy_tail x1 (copy_do3 x1 f).
  Proof.
    intros f j E.
    set (R := fun a b : ffs => b = a /\ exists j, f_from a = FOut j).
    assert (HR : R (copy_do3 x2 f) (copy_do3 x1 f)).
    { unfold copy_do3. apply loopZ_lock2.
      - subst R. cbv beta. split; [reflexivity | exists j; exact E].
      - subst R. cbv beta. intros a b [-> (j' & E')].
        pose proof (from_cp1_out x1 _ _ E') as E1. pose proof (from_cp1_out x1 _ _ E1) as E2. pose proof (from_cp1_out x1 _ _ E2) as E3.
        rewrite (cp1_out a j' E'), (cp1_out _ _ E1), (cp1_out _ _ E2). cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity|]. exists (j' + 1 + 1 + 1).
        destruct (cp1 x1 (cp1 x1 (cp1 x1 a))) as [i o h b l d op fr ob]; cbn in E3 |- *. exact E3. }
    subst R. cbv beta in HR. destruct HR as [EE [j' E']]. rewrite EE. unfold copy_tail.
    pose proof (from_cp1_out x1 _ _ E') as E1.
    rewrite (cp1_out _ _ E'), (cp1_out _ _ E1). reflexivity.
  Qed.
End Win.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dodist_md : forall k x s here f,
  match dodist k x s here f with FCont _ => True | FBreak _ md _ => md = BAD \/ md = TYPE end.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateIeqFast ()) [] "##gcp%1p%2p%3p'2g0000S10g000OQ!s-$10S11g002KS12g0041S13g004OS14g005jS15p-0g007GS16f4f3f2f1f0O5g008cS17g009?g009YS18Q13f1g00:3S19O3Q!s8,;MS1:O3O2S1;i201xi212f0i222mdi233msgn0112000021012130121122123i241fpB1124i254here!s4$5i261s!s1$6!s+$0S1<i271kpB0127Q11Q12Q13Q!uF$<hS1=!s@$4!s+$5!s+$6!s+$0Q10Q1<!sX2=DS1>g00=bS1?g00>?S1@g00>]S1Af1O1g00@;S1Bg00@YS1CQ!s%'g00A>S1DO1!s$%S1EO1O2g00AcS1FO2!sb$BAS1GQ1GQ!w-$!s/%f!s-&g00BaS1Hg00C>S1Ig00DUS1Jg00E2S1Kg00FMS1Lg00GhS1M!s\$4Q!sW$IGS1NQ1MQ1Lf2g00JcS1Of3O1O2S1Pg00LCS1Q!s7'RO1Q1@Q1Af3O1Q!uC$MbS1SQ!s%&!u;-TO2S1UO2!t;+Q1Ng00NGS1Vf5Q1RO2S1WO1Q!sK%!s:$WO2Q1Wn010!s#$!xQ$Q1R!s7-100S1XQ!uZ$ObS1Yg00P?S1ZQ1X!tj&Ig00Q[S1[!s9$!v[$S7S1\Q1UO1O2O2O1O2!tD$S1]O1S1^g00TRS1_f5!sG$1S1`Q1ZQ!sD%a!u9&5g00UmS1b!vV%VKS1cf5O1Q1IQ1JQ1aQ1`!sc%dO2Q1>Q!xu$WhS1e!sM%!x8$O2S1fg00YDS1gg00ZaS1hQ1]Q1dO2S1iQ19g00\>S1jQ!|p$\`O2S1kO3g00^RS1lg00_oS1mf5g00aNS1nf5!w&'?g00boS1o!t@+!xY/dLS1pg00efS1qQ1ig00gES1rQ!y@$hdS1s!s^%pQ1iO1S1t!u$'uO1S1vg00jAS1wQ!s6%xO2Q1qg00k\S1y!t]$m9S1zQ1u!v2'xQ1v!sj%O2S1{g00nWS1|!sB$KQ1{O1!w-${!w=%O2Q1u!xZ01!yS-!uJ&t!yh0pQ1hQ!uC$Q!u>$Q1YQ!u<'!sW$O2Q!u=,}!tf'pQ1}!sI-!sD%~O1S20Q1wQ!s1%1!t80!tM&w!t<$yf5Q1zQ1~!sw&21Q20!u_'!tX$F!sz$2!uL&!sY-hQ22!tG+S23!ta'wQ2!|a$p!s-$!vS+24Q!vN+24!vN%24!vN+22!vN3~!v_<p!vG1!vn,!tX%5O1S26!tW$!s1$7!u/125!ub'7Q26!tn,8!tn-8!tn&8!tn,5!t]1!s4?!}Q%!u53lQ!{Q%106S29f5!tb$]!tC'^Q1a!tZ'!sd7GQ15Q1?!#4b/!#6w&E!#4X%2:O2!|:&6f7f5f4g011TS2;!s0$32S2<f!wA$YQ!#5`$!su$[Q1PO1Q1\!t$&!tS&3S2=Q1PO5Q1gQ1PQ19Q!~%&14TO2S2>O3!#570!u&37Q1;!#;#<f0!x;$I!|R'LQ!#7v,Q!#7q'1Q1Of!z<&Q!s/%S2?!u1&Af2O1Q1!t]$@!{L0NQ1Vf4Q2?O2S2AO1Q!sF%!s:$AO2Q2A!#7C12?!#7C12B!tk$Y!xw$B!t?&IQ1[!s4$!vO%2@O!#7/+2@O2S2CO1S2DQ1_f!{C&S2E!si$!s?$FO2S2!#;D$!#;G7Q1b!u5$cf6O!#77'Z!v;<3Q1O!t6%S2HQ1Q!s2'I!v>+4!v>+J!v>56Q2IO2S2KO1Q!sF%!s:$KO2Q2K!v>3I!v>3L!v>-L!v>0L!v>+J!v>/JO2S2MO1S2N!xf,!s7%OQ1_f6!||'O1S2PO!#9r%Q1e!v'%!#9m%!zM$hQ2MQ2PO2S2Q!zX$kO3!|q&6Q1nf6!#9?'Q1o!se+!#3J22Q!#3J&s!sJ%pQ2QO1S2R!#3R&SO1S2TQ1wQ!s1%U!#3R'6Q1zQ2S!#3R&UQ2T!#3R+V!#3R,VO!#3R$V!uT'Q2S!#8j=6O1Q2RO!#8j6!t},Y!u$+!sW$O2Q!u%,W!#8j+2W!sI-!sD%XO1S2Y!uG$!s1$Z!#8j1!s{$w!uZ0X!uZ'ZQ2Y!uZ'!#8j-[O1!v511hQ2[!tG+S2\!#8j,\!w-&\!x[+2S2]!vN-]!vN&]!vN,[!vN22X!#8j@!vG,!vn,!tX%^O1S2_!tW$!s1$`!x>2^!ub'`Q2_!tn,a!tn-a!tn&a!tn,^!#8jg6Q29f6!u6$M!t>&2OQ2N!tU'!s_7!#6aDf!#3s8!|R$!#3]:4Q1O!#?Z&Q!#=w&b!#3Z'5!#3Z'c!#3Z47Q2bO2S2dO1Q!sF%!s:$dO2Q2d!#3Z2b!#3Z2e!#3Z,e!#3Z/e!#3Z'cO!#3Z,cO2S2f!#6$+2fO1!#3c,!s4$_f7!z'+!uA$g!#3917Q1nf7!#39/7!#39:g!#39+7!{1&gO1S2h!t''iO1S2j!yy$!s1$k!yy+7!yy$i!yy'kQ2j!yy,l!yy-l!yy&l!yy,i!#39=7O1Q2h!#398g!#39/!u$$!sW$O2Q!u%,m!#39,m!sI-!sD%nO1S2o!uG$!s1$p!#3917!#39-!uZ%n!uZ'pQ2oO!#395qO1!v511hQ2q!tG+S2r!#39,r!w-&rO!#39,s!vN-s!vN&s!vN,q!#392n!#39A!vG+!vn,!tX%tO1S2u!tW$!s1$v!x>2t!ub'vQ2u!tn,w!tn-w!tn&w!tn,t!#39b!~XCg016>!#W4$!{T$!#WB'!s4$:O3g016X!s6%!#Ct$xQ1=i281b!s}$801!}\%pB2128Q1=!s=-1!s=,!#3]+Q!#@g%!#@S,4!}C+2FQ2EO2O1S2yO!#=p,4O!#=p4CQ2yO2S2z!}]24Q1nf4!}]04!}];z!}],4!yU&zO1S2{!xE'|O1S2}!xE$!s1$~!xE+4!xE$|!u/'~Q2}!xE+30!xE,30!xE%30!xE,|!}]>4O1Q2{!}]9z!}]0!u$$!sW$O2Q!u%+3!#5/'pQ31!sI-!sD%2O1S33Q1wQ!s1%4!}]24!}]/!uZ$32!sw&34Q33!}]63!#8R%!sY,1hQ35!tG+S36!}],3!#Ax%3!#CM+2S37!vN-7!vN&!#3b'Q3!#Ml1Q32!}]B!vG+!vn,!tX%8O1S39!tW$!s1$:!u/138!ub':Q39!tn,;!tn-;!tn&;!tn,8!}]c!zw&29f4!u6$C!#=p&DQ2!{]&!~>We!#Or+2O1Q!#O`,!#>'66f8f6f5Q2;f5Q2<!#=W$Y!#JN%!#Oj%2HO!#Oj&4!#Oj+Q2H!#Og$2HQ19Q!#OZ4!#47Df6f5f4Q!#P[$4Q2x!#3e6!#3b/1!#3b06g0172f5O1!#ea+!v>D!#cy:i292IH!s2$9!#d_$f0O!sN%7o").
Qed.

Lemma dolen_md : forall k x s here f,
  match dolen k x s here f with FCont _ => True | FBreak _ md _ => md = BAD \/ md = TYPE end.
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. cbn [dolen].
  destruct (code_op here =? 0); [exact I|].
  destruct (negb (Z.land (code_op here) 16 =? 0)); [apply dodist_md|].
  destruct (Z.land (code_op here) 64 =? 0); [apply IH|].
  destruct (negb (Z.land (code_op here) 32 =? 0)); [right | left]; reflexivity.
Qed.

Lemma fast_loop_md : forall n x s F f0,
  (forall f, F f = match fast_trip x s f with
                   | FCont f' => if (f_in f' <? x_last x) && (f_out f' <? x_end x) then inl f' else inr (f', None)
                   | FBreak f' mode msg => inr (f', Some (mode, msg)) end) ->
  match iterZ n F (fun f => (f, @None (Z * option Z))) f0 with
  | (_, Some (md, _)) => md = BAD \/ md = TYPE
  | (_, None) => True
  end.
Proof.
  intros n x s F f0 HF.
  enough (G : forall k f, match iterZ (Z.of_nat k) F (fun f => (f, @None (Z * option Z))) f with
                        | (_, Some (md, _)) => md = BAD \/ md = TYPE | (_, None) => True end).
  { destruct (Z.le_gt_cases n 0); [rewrite iterZ_le0 by lia; exact I|]. rewrite <- (Z2Nat.id n) by lia. apply G. }
  induction k as [|k IH]; intros f; [rewrite iterZ_le0 by lia; exact I|].
  rewrite iterZ_step by lia. rewrite HF. unfold fast_trip.
  pose proof (dolen_md 4 x s (code_at s (is_lencode s) (Z.land (f_hold (fpull2_if x f)) (x_lmask x))) (fpull2_if x f)) as M.
  destruct (dolen 4 x s _ (fpull2_if x f)) as [f'|f' md msg].
  - destruct (_ && _); [| exact I]. replace (Z.of_nat (S k) - 1) with (Z.of_nat k) by lia. apply IH.
  - exact M.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Trip.
  Variables (s1 s2 : inflate_state) (x1 x2 : ffx).
  Hypothesis Xin : x_input x2 = x_input x1.
  Hypothesis Xlast : x_last x2 = x_last x1.
  Hypothesis Xbeg : x_beg x2 = x_beg x1.
  Hypothesis Xend : x_end x2 = x_end x1.
  Hypothesis Xws : x_wsize x2 = x_wsize x1.
  Hypothesis Xwh : x_whave x2 = x_whave x1.
  Hypothesis Xwn : x_wnext x2 = x_wnext x1.
  Hypothesis Xlm : x_lmask x2 = x_lmask x1.
  Hypothesis Xdm : x_dmask x2 = x_dmask x1.
  Hypothesis Xsane : x_sane x2 = x_sane x1.
  Hypothesis Xsane1 : x_sane x1 <> 0.
  Hypothesis WIN : forall i, 0 <= i < x_whave x1 -> arr_get (x_window x2) i = arr_get (x_window x1) i.
  Hypothesis WD1 : 0 <= x_whave x1 <= x_wsize x1.
  Hypothesis WD2 : 0 <= x_wnext x1 <= x_wsize x1.
  Hypothesis WD3 : x_wsize x1 <> 0 -> x_whave x1 < x_wsize x1 -> x_wnext x1 = x_whave x1.
  Hypothesis LC : is_lencode s2 = is_lencode s1.
  Hypothesis DC : is_distcode s2 = is_distcode s1.
  Hypothesis CO : forall i, 0 <= i < is_next s1 -> arr_get (is_codes s2) i = arr_get (is_codes s1) i.
  Hypothesis TL : TV LENS (is_codes s1) (is_next s1) (is_lencode s1) (is_lenbits s1).
  Hypothesis TD : TV DISTS (is_codes s1) (is_next s1) (is_distcode s1) (is_distbits s1).
  Hypothesis Xlm1 : x_lmask x1 = zmask (is_lenbits s1).
  Hypothesis Xdm1 : x_dmask x1 = zmask (is_distbits s1).

  (* [comment removed for export] *)
  Lemma read_root : forall ty p rb, TV ty (is_codes s1) (is_next s1) p rb ->
    forall h, code_at s2 p (Z.land h (zmask rb)) = code_at s1 p (Z.land h (zmask rb)).
  Proof.
    intros ty [off| |] rb T h; cbn [code_at]; [| reflexivity | reflexivity].
    destruct T as (ext & Ho & He & T). destruct (tab_ok_root _ _ _ _ T) as (R1 & R2 & _).
    pose proof (zmask_index h rb ltac:(lia)). apply CO. lia.
  Qed.

  (* [comment removed for export] *)
  Definition followD (e : Z) : Prop := Z.land (code_op e) 16 = 0 /\ Z.land (code_op e) 64 = 0.
  Definition followL (e : Z) : Prop := code_op e <> 0 /\ followD e.
  Fixpoint okn (fol : Z -> Prop) (p : codeptr) (n : nat) (e : Z) : Prop :=
    match n with
    | O => True
    | S n' => fol e -> forall h,
        code_at s2 p (code_val e + Z.land h (zmask (code_op e))) = code_at s1 p (code_val e + Z.land h (zmask (code_op e)))
        /\ okn fol p n' (code_at s1 p (code_val e + Z.land h (zmask (code_op e))))
    end.

  Lemma okn_nofollow : forall fol p n e, ~ fol e -> okn fol p n e.
  Proof. intros fol p [|n] e NF; cbn; [exact I|]. intros F. exfalso. exact (NF F). Qed.

  Lemma okn_fixed : forall fol p n e, match p with CDyn _ => False | _ => True end -> okn fol p n e.
  Proof.
    intros fol p n. induction n as [|n IH]; intros e Hp; cbn; [exact I|]. intros _ h.
    destruct p as [off| |]; [destruct Hp| |]; (split; [reflexivity | apply IH; exact I]).
  Qed.

  Lemma term_LENS_nofollow : forall mb e, term_ok LENS mb e = true -> ~ followL e.
  Proof.
    intros mb e T [NZ [L16 L64]]. apply term_ok_LENS in T. destruct T as (_ & [[O _] | [(O & _) | [O _]]]).
    - exact (NZ O).
    - destruct (op_base_tests (code_op e) ltac:(lia)) as (O16 & _). lia.
    - exact (O L64).
  Qed.
  Lemma term_DISTS_nofollow : forall mb e, term_ok DISTS mb e = true -> ~ followD e.
  Proof.
    intros mb e T [L16 L64]. apply term_ok_DISTS in T. destruct T as (_ & [(O & _) | [O _]]).
    - destruct (op_base_tests (code_op e) ltac:(lia)) as (O16 & _). lia.
    - exact (O L64).
  Qed.

  (* [comment removed for export] *)
  Lemma okn_root : forall ty (fol : Z -> Prop) p rb, TV ty (is_codes s1) (is_next s1) p rb ->
    (forall mb e, term_ok ty mb e = true -> ~ fol e) ->
    forall n h, okn fol p n (code_at s1 p (Z.land h (zmask rb))).
  Proof.
    intros ty fol p rb T NF n h. destruct p as [off| |]; [| apply okn_fixed; exact I | apply okn_fixed; exact I].
    destruct T as (ext & Ho & He & T).
    destruct (tab_ok_root _ _ _ _ T) as (R1 & R2 & _).
    pose proof (zmask_index h rb ltac:(lia)) as Hx.
    destruct (tab_root_entry ty _ rb ext (Z.land h (zmask rb)) T Hx) as (B & R & RE & [[NL TM] | (Q1 & Q2 & Q3 & Q4 & SUB)]).
    - apply okn_nofollow. exact (NF _ _ TM).
    - destruct n as [|n]; cbn [okn]; [exact I|]. intros _ h'. cbn [code_at cat] in *.
      pose proof (zmask_index h' (code_op (arr_get (is_codes s1) (off + Z.land h (zmask rb)))) ltac:(lia)) as Hx'.
      split.
      + apply CO. lia.
      + apply okn_nofollow. destruct (SUB (Z.land h' (zmask (code_op (arr_get (is_codes s1) (off + Z.land h (zmask rb)))))) Hx') as [_ TM'].
        exact (NF _ _ TM').
  Qed.

  Local Notation lc := (is_lencode s1).
  Local Notation dc := (is_distcode s1).

  Lemma fpull_fx : fpull x2 = fpull x1.
  Proof. extensionality f. apply (fpull_x x1 x2 Xin). Qed.
  Lemma fpull2_if_fx : fpull2_if x2 = fpull2_if x1.
  Proof. extensionality f. apply (fpull2_if_x x1 x2 Xin). Qed.

  Ltac xrw := rewrite ?fpull_fx, ?fpull2_if_fx, ?Xin, ?Xlast, ?Xbeg, ?Xend, ?Xws, ?Xwh, ?Xwn, ?Xlm, ?Xdm, ?Xsane.

  (* [comment removed for export] *)
  Definition DPRE (x : ffx) (here : Z) (f : ffs) : ffs :=
    let op := code_bits here in
    let f := fdrop f op in
    let op := code_op here in
    let f := fset_dist f (code_val here) in
    let op := Z.land op 15 in
    let f := if f_bits f <? op then
               let f := fpull x f in
               if f_bits f <? op then fpull x f else f
             else f in
    let f := fset_dist f (wrap32 (f_dist f + Z.land (wrap32 (f_hold f)) (zmask op))) in
    fdrop f op.
  Definition DTAIL (x : ffx) (f : ffs) : fstep :=
    let op := wrap32 (f_out f - x_beg x) in
    if op <? f_dist f then
      let op := wrap32 (f_dist f - op) in
      if (x_whave x <? op) && negb (x_sane x =? 0) then
        FBreak (fset_op f op) BAD (Some MSG_invalid_distance_too_far_back)
      else
      let f := fset_op f op in
      let f :=
        if x_wnext x =? 0 then
          let f := fset_from f (FWin (x_wsize x - f_op f)) in
          if f_op f <? f_len f then
            let f := fset_len f (wrap32 (f_len f - f_op f)) in
            let f := copy_op x f in
            fset_from f (FOut (f_out f - f_dist f))
          else f
        else if x_wnext x <? f_op f then
          let f := fset_from f (FWin (x_wsize x + x_wnext x - f_op f)) in
          let f := fset_op f (wrap32 (f_op f - x_wnext x)) in
          if f_op f <? f_len f then
            let f := fset_len f (wrap32 (f_len f - f_op f)) in
            let f := copy_op x f in
            let f := fset_from f (FWin 0) in
            if x_wnext x <? f_len f then
              let f := fset_op f (x_wnext x) in
              let f := fset_len f (wrap32 (f_len f - f_op f)) in
              let f := copy_op x f in
              fset_from f (FOut (f_out f - f_dist f))
            else f
          else f
        else
          let f := fset_from f (FWin (x_wnext x - f_op f)) in
          if f_op f <? f_len f then
            let f := fset_len f (wrap32 (f_len f - f_op f)) in
            let f := copy_op x f in
            fset_from f (FOut (f_out f - f_dist f))
          else f in
      let f := copy_while3 x f in
      FCont (copy_tail x f)
    else
      let f := fset_from f (FOut (f_out f - f_dist f)) in
      let f := copy_do3 x f in
      FCont (copy_tail x f).

  Lemma dodist_S_dist : forall k x s here f, Z.land (code_op here) 16 <> 0 ->
    dodist (S k) x s here f = DTAIL x (DPRE x here f).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateIeqFast ()) [] "##LSp%1p%2p'2g0000g0010g002Kg0041S!s3$4OS11g017QS12g009YS13Q!sA$>?S14g00>]S15f1O1g00@;S16g00@YS17Q!s%'g00A>S18O1!s$%S19O1S1:O2g00AcS1;O3O!t4$jg00BAS1<g018HS1=Q1<Q13g005jS1>!s4$>g00=DS1?f0O1!s8+BaS1@g00C>S1Ag00DUS1Bg00E2S1Cg00FMS1Dg00GhS1E!s\$1Q!sW$IGS1FQ1EQ1Df2g00JcS1Gf3O1O2S1Hg00LCS1I!s7'JO1Q14Q15f3O1Q!ub$MbS1KQ!s%&!uZ-LO2S1MO2!t;+Q1Fg00NGS1Nf5Q1JO2S1OO1Q!sK%!s:$OO2Q1On010!s#$20000Q1J!s7-100S1PQ!uZ$ObS1Qg00P?S1RQ1P!tj&Ag00Q[S1S!s9$!w^$S7S1TQ1MO1O2O2O1O2!tD$S1UO1S1Vg00TRS1Wf5!sG$1S1XQ1RQ!sD%Y!u9&>g00UmS1Z!vV%VKS1[f5O1Q1AQ1BQ1YQ1X!sc%\O2Q1?g00=bS1]g00WhS1^!sR%;!tM%g00YDS1_g00ZaS1`Q1UQ1\O2S1ag00:3S1bg00\>S1c!z+%\`O2S1dO3g00^RS1eg00_oS1ff5g00aNS1gf5!w1']g00boS1h!tB+!x`/dLS1ig00efS1jQ!t?$gES1kQ!yG$hdS1l!s^%iQ1aO1S1m!u&%S1nO1S1og00jAS1pQ!s6%qO2Q1jg00k\S1r!t]$m9S1sQ1n!v9'qQ1o!sj%O2S1tg00nWS1u!sB$CQ1tO1!w5$t!wD%O2Q1n!xa01!yZ-!uJ&m!yo0iQ1`Q!uC$Q!u>$Q1QQ!u<'!sW$O2Q!u=,v!tf'iQ1v!sI-!sD%wO1S1xQ1pQ!s1%y!t80!tM&p!t<$rf5Q1sQ1w!sw'yQ1x!u_'!tX$;!sz%z!tP%!sY-`Q1z!tG+S1{!sh'pQ1{!wB&{!tb'O2S1|Q!vN,|!vN&|!vN,z!vN3w!v_<i!vG1!vn,!tX%}O1S1~!tW$}O1S20!u/2}!tx&20Q1~!tn+21!tn,21!tn%21!tn,}!t]1!s4?!}X%!u53eQ!{Q%106S22f5!tb$U!tC'VQ1Y!tZ'!sd7<Q1>Q1]!#4i/!#7E&9!#4_%23O2!|:$g007GS24f6f5f4g011TS2!s0%32S26f4O1!yw$I!sp%4Q1SQ1HO1Q1T!t,&!tX&3Q1HO5Q1_Q1HQ1bQ!~'&14TO2S27O3!#5@0!u+1g018hS28!ul$:KS29f5f3f2O3O2O3i201bpB0120g016XQ!#8l&!xR$A!yA'DQ!#8<,Q!#87'1Q1Gf!x_%2:Q1I!s2';!uF&5f2O1Q1LO2S2<!{f0FQ1Nf4Q2;O2S2=O1Q!sF%!s:$=O2Q2=!#7d12;!#7d12>!tn$Q!y9$>!t?&AQ1S!s4$!vd%2<O!#7P+2<O2S2?O1S2@Q1Wf4!ym%S2A!si$!s?$B!#7K&Q1Z!tv$[!wl%!zi%BQ2A!sY%CO2Q1?!xy$^!sH%!#77%!wk$`Q2?Q2CO2S2D!wv$dO3!z9&4Q1gf4!#6_'Q1h!se+!|j32D!|j'l!sJ%iQ2DO1S2E!|r&2FO1S2GQ1pQ!s1%H!|r+4Q1sQ2F!u/'HQ2G!|r,I!|r-I!|r&I!|r+2F!#62=4O1Q2E!#627!t},Q!u$+!sW$O2Q!u%,J!#62+2J!sI-!sD%KO1S2L!uG$!s1$!#>50!vI&p!uZ0K!uZ'MQ2LO!#6242NO1!v511`Q2N!tG+S2O!#62+2O!w-&OO!#62+2P!vN-P!vN&P!vN,N!vN22K!#62@!vG,!vn,!tX%QO1S2R!tW$!s1$S!x>2Q!ub'SQ2R!tn,T!tn-T!tn&T!tn,Q!#62g4Q22f4!u6$?!t>&2@Q2BO!#6,;S2UO2Q13Q1>Q2UQ28f4Q29f4f2f1O3O2S2VO3e!sG&!}'&?Q1!~k$U!#6j22O1Q!#6X'Q24f5f4f3Q25f3Q26!#6?$Q!#40%!#6I%2:O!#6I&2!#6I,2:!#6I$2:Q1bQ!#6<BQ!ts&!tV/1:O2S2W!tY$S2Xg01;m!u=$<Q2XQ1=O3Q1!uo%0!#8x-!s\$YQ!#Ht$pB1000!sN,!su%!sN$!so$1]Q!sR%2!sw$!sU%g01<H!sQ&2f0O4O6!v~'4g0172f5O1f4f3!w%$5!u2%i211HpB0121i221f!s1$2i234here!s4$3i241s!s1$4i251x!s1$5i261k!s1$6o").
Qed.

  Lemma DPRE_x : forall here f, DPRE x2 here f = DPRE x1 here f.
  Proof. intros here f. unfold DPRE. xrw. reflexivity. Qed.

  Lemma DPRE_fields : forall x here f, 0 <= f_dist (DPRE x here f) < 2 ^ 32 /\ f_len (DPRE x here f) = f_len f.
  Proof.
    intros x here [i o h b l d op fr ob]. unfold DPRE. cbv zeta.
    destruct (_ <? _); [destruct (_ <? _)|]; cbn; (split; [apply wrap32_range | reflexivity]).
  Qed.

  (* [comment removed for export] *)
  Lemma copy_op_fields : forall x f, 1 <= f_op f < 2 ^ 32 ->
    f_len (copy_op x f) = f_len f /\ f_dist (copy_op x f) = f_dist f /\ f_out (copy_op x f) = f_out f + f_op f.
  Proof.
    intros x f H. rewrite copy_op_eq by exact H.
    destruct (cpn_fields x (Z.to_nat (f_op f)) f) as (_ & _ & _ & L & D & _ & O & _).
    rewrite f_len_set_op. split; [exact L|].
    destruct (cpn x (Z.to_nat (f_op f)) f) as [i o hh b l d op fr ob]; cbn in *. split; [exact D | lia].
  Qed.

  Lemma DTAIL_cong : forall f, 0 <= f_len f < 2 ^ 32 -> 0 <= f_dist f < 2 ^ 32 -> DTAIL x2 f = DTAIL x1 f.
  Proof.
    intros [i o h b l d op fr ob] HL HD. cbn in HL, HD. unfold DTAIL. xrw. fred.
    set (opw := wrap32 (o - x_beg x1)). pose proof (wrap32_range (o - x_beg x1)) as Ropw. fold opw in Ropw.
    destruct (Z.ltb_spec opw d) as [LT|GE].
    2:{ f_equal. apply (d3tail_out x1 x2 _ (o - d)). reflexivity. }
    rewrite (wrap32_id (d - opw)) by lia.
    destruct (Z.ltb_spec (x_whave x1) (d - opw)) as [FAR|NEAR]; cbn [andb].
    { rewrite (proj2 (Z.eqb_neq _ _) Xsane1). reflexivity. }
    fred.
    assert (WLE : x_wnext x1 <= x_whave x1) by (destruct (Z.eq_dec (x_wsize x1) 0); [lia|]; destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [rewrite (WD3 ltac:(lia) ltac:(lia)); lia | lia]).
    destruct (Z.eqb_spec (x_wnext x1) 0) as [W0|W0].
    - (* [comment removed for export] *)
      assert (FULL : x_whave x1 = x_wsize x1) by (destruct (Z.eq_dec (x_wsize x1) 0); [lia|]; destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (WD3 ltac:(lia) ltac:(lia)); lia | lia]).
      destruct (Z.ltb_spec (d - opw) l) as [L1|L1].
      + rewrite (wrap32_id (l - (d - opw))) by lia.
        set (F := mkF i o h b (l - (d - opw)) d (d - opw) (FWin (x_wsize x1 - (d - opw))) ob).
        rewrite (copy_op_win x1 x2 F (x_wsize x1 - (d - opw))); [| cbn; lia | reflexivity | intros k Hk; apply WIN; cbn in Hk; lia].
        destruct (copy_op_fields x1 F ltac:(cbn; lia)) as (FL & FD & FO).
        f_equal. apply (w3tail_out x1 x2 _ (f_out (copy_op x1 F) - f_dist (copy_op x1 F))); [| reflexivity].
        fred. destruct (copy_op x1 F); cbn in FL |- *. subst. cbn in HL. lia.
      + f_equal. apply (w3tail_win x1 x2 _ (x_wsize x1 - (d - opw))); [cbn; lia | reflexivity | intros k Hk; apply WIN; cbn in Hk; lia].
    - destruct (Z.ltb_spec (x_wnext x1) (d - opw)) as [WR|NW].
      + (* [comment removed for export] *)
        assert (FULL : x_whave x1 = x_wsize x1) by (destruct (Z_lt_le_dec (x_whave x1) (x_wsize x1)); [pose proof (WD3 ltac:(lia) ltac:(lia)); lia | lia]).
        rewrite (wrap32_id (d - opw - x_wnext x1)) by lia.
        destruct (Z.ltb_spec (d - opw - x_wnext x1) l) as [L1|L1].
        * rewrite (wrap32_id (l - (d - opw - x_wnext x1))) by lia.
          set (F := mkF i o h b (l - (d - opw - x_wnext x1)) d (d - opw - x_wnext x1) (FWin (x_wsize x1 + x_wnext x1 - (d - opw))) ob).
          rewrite (copy_op_win x1 x2 F (x_wsize x1 + x_wnext x1 - (d - opw))); [| cbn; lia | reflexivity | intros k Hk; apply WIN; cbn in Hk; lia].
          destruct (copy_op_fields x1 F ltac:(cbn; lia)) as (FL & FD & FO).
          destruct (copy_op x1 F) as [i2 o2 h2 b2 l2 d2 op2 fr2 ob2] eqn:EF. cbn in FL, FD, FO. fred. subst l2 d2.
          destruct (Z.ltb_spec (x_wnext x1) (l - (d - opw - x_wnext x1))) as [L2|L2].
          -- rewrite (wrap32_id (l - (d - opw - x_wnext x1) - x_wnext x1)) by lia.
             set (F2 := mkF i2 o2 h2 b2 (l - (d - opw - x_wnext x1) - x_wnext x1) d (x_wnext x1) (FWin 0) ob2).
             rewrite (copy_op_win x1 x2 F2 0); [| cbn; lia | reflexivity | intros k Hk; apply WIN; cbn in Hk; lia].
             destruct (copy_op_fields x1 F2 ltac:(cbn; lia)) as (FL2 & FD2 & FO2).
             f_equal. apply (w3tail_out x1 x2 _ (f_out (copy_op x1 F2) - f_dist (copy_op x1 F2))); [| reflexivity].
             fred. destruct (copy_op x1 F2); cbn in FL2 |- *. subst. cbn in HL. lia.
          -- f_equal. apply (w3tail_win x1 x2 _ 0); [cbn; lia | reflexivity | intros k Hk; apply WIN; cbn in Hk; lia].
        * f_equal. apply (w3tail_win x1 x2 _ (x_wsize x1 + x_wnext x1 - (d - opw))); [cbn; lia | reflexivity | intros k Hk; apply WIN; cbn in Hk; lia].
      + (* [comment removed for export] *)
        destruct (Z.ltb_spec (d - opw) l) as [L1|L1].
        * rewrite (wrap32_id (l - (d - opw))) by lia.
          set (F := mkF i o h b (l - (d - opw)) d (d - opw) (FWin (x_wnext x1 - (d - opw))) ob).
          rewrite (copy_op_win x1 x2 F (x_wnext x1 - (d - opw))); [| cbn; lia | reflexivity | intros k Hk; apply WIN; cbn in Hk; lia].
          destruct (copy_op_fields x1 F ltac:(cbn; lia)) as (FL & FD & FO).
          f_equal. apply (w3tail_out x1 x2 _ (f_out (copy_op x1 F) - f_dist (copy_op x1 F))); [| reflexivity].
          fred. destruct (copy_op x1 F); cbn in FL |- *. subst. cbn in HL. lia.
        * f_equal. apply (w3tail_win x1 x2 _ (x_wnext x1 - (d - opw))); [cbn; lia | reflexivity | intros k Hk; apply WIN; cbn in Hk; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma dodist_cong : forall k here f, okn followD dc k here -> 0 <= f_len f < 2 ^ 32 ->
    dodist k x2 s2 here f = dodist k x1 s1 here f.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflateIeqFast ()) [] "#$8|p%1p%2p%3p%4p'2g0000S10g000OQ!s-$41S11g004OS12g01<iS13g01>JS14g0132S15p,2s1O1f2f1O4g01?oS16g01@JS17g00AcS18g00jAS19f1O1O2g01@fS1:Q!s7%g01ABg00@;S1;g00@YS1<g00A>S1=O1O1Q1;Q1<!s%1!s?$O1O1S1>O1S1?O1O2S1@O2O2S1Ag009YS1Bg005jS1Cg007GS1Df4p,2x2p,2s2f3f2O5Q!s;'1!u@$!s;%O3pB1000!s+%i201fpB1120i214here!s4$1S1Ei221kpB0122Q11Q12Q13Q14Q!v7+g01A_S1Ff1O4Q1Ag016XS1GQ1CQ1DQ1F!tI42i232HL!sz$3i242OK!s2$4!s+$0!s+$1Q10Q1E!t@<72S1Hf3O1!tD,B>S1Ig00>?S1Jg00>]S1Kf3!v|&!vb$LO2S1MQ18!wi$B`S1NQ1B!t3$!s<$3g00=bS1O!s6&2O2Q1OQ1JQ1Kf4O1Q1LO2!se&0BAS1PQ!sh,!sK$5!sK-3!s@$!u|%Hf9O1!w`-7f6O5S1Q!sC1!vE&!sC&RO3S1Sf1!t/06!t//S1Tg017jS1Ug01CCS1V!vD,Q1V!tO'PQ!y7$=DS1W!uG,8!uG/O1S1X!sP+BaS1Yg00C>S1Zg00DUS1[g00E2S1\g00FMS1]g00GhS1^!s\$2Q!sW$IGS1_Q1^Q1]f7g00JcS1`f8!zz%ag00LCS1b!s7'cO1!tZ/;g00MbS1dQ!s%&!{j-eO2S1fO2S1g!t>+Q1_g00NGS1h!vy$Q1cO2S1iO1Q1fO2Q!s=+iO2Q1in010!s#$20000Q1c!s7-100S1jQ!uc$ObS1kg00P?S1lQ1j!ts&Zg00Q[S1m!s9$O1g00S7S1nQ1fO1S1oO2O2O1O2!tJ$S1pO1S1qg00TRS1r!tW$O1!w-%sQ1lQ!sG%tO2!w;+UmS1u!ve%VKS1v!sZ&Q1ZQ1[Q1tQ1s!sf%wO2Q!x7$g00WhS1x!sP+!x7&y!z_$YDS1zg00ZaS1{Q1pQ1wO2S1|g00:3S1}g00\>S1~Q11g00\`O2S20!{j$^RS21g00_oS22!t'$g00aNS23!vo&!wG%Og00boS24!tN/S25!y#/dLS26g00efS27Q!tK$gES28Q!yf$hdS29!sd'26Q1|O1S2:!vg%S2;O1S2<Q19Q!s1%=O2Q27g00k\S2>!tg'm9S2?Q2;!vG&2=Q2<!sh%O2S2@g00nWS2A!vc$\Q2@O1Q1l!s-$!ww&2;!xx01!yw,!uQ,2:O2!s>-6Q1{Q!uG$Q!uB$Q1kQ!u@-!s]'O2S2BQ!uG,C!tr'6Q2C!sO1!sG%DO1S2E!uh$!s1$F!tD0!w/,9Q27Q!uy&Q2?Q2D!t$'FQ2E!ut'!tj$!|z%2G!ua%!s\01{Q2G!t|1H!z,'9Q2H!w[%2H!tn'O2S2IQ!vi,I!vi&I!vi,G!vi22D!vz<6!v_0!w11!t[%JO1S2K!tZ$!s1$L!u842J!un'LQ2K!tt,M!tt-M!tt&M!tt,J!tc1!s4?!~5%!uL31Q!|#+106S2N!t`&7Q1p!tI'qQ1t!t`'!sj5S2O!~X%!#771!#>H$?O1O1S2P!#7D%S2QQ1Df:!t4$p,2s2g011TS2R!#9E$0Q1kQ!#6V$!sr$mQ1aO1Q1n!s}&!v5'SO3Q1aO5Q1zQ1aQ1}Q!~]&14TO2S2TO3S2U!#6#0!x-6CQ!#8z&Q1Y!yG'\Q1]Q!#8\+!#7M/!#71%1!#7H$2V!#7H01Q2VO2Q2V!#7HB2W!t;$k!x=$W!#7>&Q1m!s4$O1Q!#7+22XO1S2YQ!#7#$!u}%1S2Z!sg$!sB$[!#7#&Q1u!tz$v!sP&!yn'[Q2Z!s\%\!#6u&Q!#6p$1!#6p+2]O2!vr${Q2XQ2\O2S2^Q1}Q20O3!yD,1Q!#6@$!{l+O!{]&!sq'S2_!|/32^!|/'9!sP'26Q2^O1S2`!|7'aO1S2b!|7$!s1$c!|7/1!|7$a!uG'cQ2b!|7,d!|7-d!|7&d!|7,a!#5p@!t\$`!#5p7!u-+!#5p'1!#5G'!wO$S2eQ!u8,f!#5p,f!sO1!sG%gO1S2h!uY$!s1$i!#5p41!#5p1!uo%g!t$'iQ2hO!#5p5jO1!vM41{Q2j!t|1k!#5p,k!wL&kO!#5p,l!vi-l!vi&l!vi,j!#3J2g!#5p@!xg,!w10!t[%mO1S2n!tZ$!s1$o!x_5m!un'oQ2n!tt,p!tt-p!tt&p!tt,m!#5pj1Q!#5k$1!tf$X!tD&2YQ2[O!#5k=q!}D&!#5G,!#G<$Q!#5B$1!#F_,!#4}+!#4b2S2r!tz23i251cpB0125Q1UQ11Q18!s+$!#GI+!~<%f0!~4+sQ!#7K'!#7#3!t^&2!t^H!#6B72sQ2qQ!tx761z!tx$6Q1I!#8j%7O1Q2PO2S2t!tm$!#K?+!s7%3Q1O!s1&2S2uO2!u$$!#Kf39!sm&!#Kf/PQ1Cf1Q1Df=!uV@!#9Z$;!#9Z+]f:Q1`f;!zR%vO1S2w!#9k%;!#9k+xO3S2yQ2v!#9n$2vQ1}Q!#9a$z!#8@2!tY2!xi=!s{${!s{%!sm3O3!#MK1:!ul/S2|f9g01Dc!sJ0!uM$!#Nx/!s@/!sd+f4f0O4Q2wO2Q16!wI'yQ2{O3!#Q^2f=Q2{O4!sP0!vs:<!vs/;Q1`f<!}J%!vm&<!vm,}O3!v/7}O3S2~!tS6>Q2~O4!#QB'f?!xRF=!t]/<Q1`f=!xR$30!t`+=!t`+31O3Q30!#Vh$?!w}@!sQ+O3f0!v1B>!tR/=Q1`f>!v10>!tO,2!v1832O3!v-6A!sQ6!t@%?!t@/>Q1`f?!t@0?!t@'O3O4!#3K%!sr;@!sr/?Q1`f@!v`%3!su+@!u7,4O3S35!#4=,DfC!wm,f0Q1]f@Q1`fA!sk%6!w3%C!w3@!tW%A!tW+36!tI+A!u@,Q36!#[U$0126fAQ35Q3!wc$!zt%7Q18Q19f0O1O2Q!#]i$!xs$@O2O2!x1BB!u{/1Q1`fB!vo0B!ux,7!x197!x18E!ud<C!t@/2Q1`fC!t@0C!x11!uW,Q1]f3Q1`fD!sV%S38!uf%38!ub&i273OK'pB1127i281E!s1$8!s+$3f?!x+$!s%3g01E>g01F]!t;/g01H1S39f8f7f6f5f4f3f2f1f0O9O1S3:!tI&:!w,IS!uk-Q39f!s~4O9Q1`fS!v$0S!wB,;!wB9;!wB8V!wB<T!tU2:!tW3!tU%T!tU0T!wW/f2!wY2Q39f;!so3!sm%U!wn'<!vK&<!vK&e!{1$7!s+$8!#bC&94f_ob!s4$9i2:6f_from!s6$:i2;4f_op!s4$;i2<6f_dist!s6$<i2=5f_len!s5$=i2>6f_bits!s6$>i2?6f_hold!s6$?i2@5f_ou!sd%@i2A4f_i!sc%A!x^7n0112001019112A12@12?12>12=12<12;12:129f=!sU$3O4!xu634O3f1O6!up/!sU$2n!t%$0!t-$2!#;j%i2B1apB212Bi2C3L6!#eO$Cf0!#e1$QS3=Q2|O1Q!#fD$2zO2!sH,i2D1bi2E1ri2F1ei2G1nn10212D12E01021112F1012G!t3$D!s+$E!#BG4!xT$!#BH$3>!s?'!#P]:!#PT$^Q1]f6Q1`f7!#5_$?Q1b!s2'!#6q&!#Ac$1eO2S3AO2S3B!sk1!#aL%3@O2S3CO1Q3AO!#ac+3CO2Q3C!#@#13@!#C+/0S3D!#QA+3D!tH&ZQ1m!s4$!{E%3AO1S3EO!#QI&!t\%FO1S3GQ!#aJ03H!so$!sB$IO!#QI6!#a@+3IQ3H!s\%JO2Q1yO!#Q2&3FQ3JO2S3K!#Q242Q!#`L0!#`5,!#K7%3K!#Px/!#_y%3KO1S3L!u9%S3MO1S3NQ19Q!s1%O!#Z133M!tv'OQ3NO!#K?&3P!#K?+3PO1!uf$P!uu%O2Q3M!#L|;!#[_'3LO!#Px6!u-,BQ!tw,Q!#P_+3QO!#_Q43RO1S3S!u@$!s1$TO!#_QH3R!uV'TQ3SO!#P_43UO!#_Q73U!#_Q/3V!#P_+3V!w3&V!tn'O2S3W!vP-W!vP&W!vP,U!vP23R!va<!xN2!vp0!t[%XO1S3Y!tZ$!s1$Z!xF5X!un'ZQ3Y!tt,[!tt-[!tt&[!tt,X!#PQ>!#Li1!#_Q@Q!#_L,3F!tD&3GQ3IO!#P_;!#N%&uQ1Df!{=%p!#Fx?7!#:c'3?!#:C'7!#;r+\O3Q3?!#L8$3?!#L8'3]!#OWE!#5<C!#4X71!#4X%^!#4X01Q3^O2Q3^!#4XC_!#4X,_!#4X/_O1O1Q!#4P3`O1S3a!#^s13b!sg$!sB$cO!#^s@3cQ3b!s\%dO2Q!#^\,3`Q3dO2S3e!#^\D!#^J43e!#^J63eO1S3f!{0'gO1S3h!{0$!s1$i!#Xi33!#[Y&3iQ3!#[Y'S3j!{0-j!{0&j!{0,g!#4P@!vi$f!#4P8!u-+eQ!tw,k!#4P,k!#^153lO1S3m!u@$!s1$nO!#^1H3l!uV'nQ3mO!#4P5oO!#^173o!#^1/3p!#4P,p!w3&!#[r'O2S3q!vP-q!vP&q!vP,o!#4P2l!#4PAe!#^13!vM,rO1S3s!tZ$!s1$t!xF5r!un'tQ3s!tt,u!tt-u!tt&u!tt,r!#4Pj!#^1/3`!#4P&aQ3cO!#4PM!#SD<!#4''!#3u@O3e!#A?-LO2f0O6!so&2O1p,2DCO6Q1Sei2H3L1!#Dg$Hf0O1Q3=Q1TO1Q1UQ1Cg018hS3!#?g$g01:KS3w!s3$f7f6O3S3xO2!~f$BQ1Cf0!$$]%:!$$]/8f7!#Pp'0!s~%Q!sy%1Q!st%1!st'y!st-!sJ&2!sJ&2!sn$3!uB$!sr/2Q3y!y[$!sZ/f0O2!t24!sf$S3zO2!sg'g01IL!tO-Q16!#KG,lQ3yO1S3{!#K#%{!#NL019!sF$Q19f6O1O3O2!se4zO1S3|!se&|!se5z!se%7O1!#_s'!uk11f9f8O3S3}!uF/}O2!#Y6$!t:/!sV&:f9O3O1S3~!tE&~!tE5!sQ&;f:O3!tP%:O1O3g01K5!sD+<f;O3S40!#d[&9!#^`$1!tD+!w&$1:f0!t/&!vq$6f9Q19Q40O1f0O6f1O3i2I1!$1c$Ii2J1D!s1$J!#Ke10!#Ke+!#K`$Q3xg01L]!w_$2O6Q1Rg01NAS41!|4/f7f6f0O6O6Q1QQ!sB'!$03+!sB%!{E,!#Kp,0!#Kp&1!#Kp1!sT$!y8%!$3Y/i2K2IH!s2$!$3w$2f0O!sH%2o").
Qed.

  (* [comment removed for export] *)
  Definition LPRE (x : ffx) (here : Z) (f : ffs) : ffs :=
    let op := code_bits here in
    let f := fdrop f op in
    let op := code_op here in
    let f := fset_len f (code_val here) in
    let op := Z.land op 15 in
    let f := if negb (op =? 0) then
               let f := if f_bits f <? op then fpull x f else f in
               let f := fset_len f (wrap32 (f_len f + Z.land (wrap32 (f_hold f)) (zmask op))) in
               fdrop f op
             else f in
    fpull2_if x f.
  Lemma dolen_S_len : forall k x s here f, code_op here <> 0 -> Z.land (code_op here) 16 <> 0 ->
    dolen (S k) x s here f =
      (let f := LPRE x here f in
       dodist 4 x s (code_at s (is_distcode s) (Z.land (f_hold f) (x_dmask x))) f).
  Proof.
    intros k x s here f H0 H16. cbn [dolen]. rewrite (proj2 (Z.eqb_neq _ _) H0). rewrite (proj2 (Z.eqb_neq _ _) H16). cbn [negb].
    unfold LPRE. reflexivity.
  Qed.
  Lemma LPRE_x : forall here f, LPRE x2 here f = LPRE x1 here f.
  Proof. intros here f. unfold LPRE. xrw. reflexivity. Qed.
  Lemma LPRE_len : forall x here f, 0 <= f_len (LPRE x here f) < 2 ^ 32 \/ f_len (LPRE x here f) = code_val here.
  Proof.
    intros x here [i o h b l d op fr ob]. unfold LPRE. cbv zeta.
    destruct (negb _).
    - left. unfold fpull2_if. destruct (_ <? _); destruct (_ <? _); fred; apply wrap32_range.
    - right. unfold fpull2_if. destruct (_ <? _); fred; reflexivity.
  Qed.

  Lemma dolen_cong : forall k here f, okn followL lc k here ->
    dolen k x2 s2 here f = dolen k x1 s1 here f.
  Proof.
    induction k as [|k IH]; intros here f OK; [reflexivity|].
    destruct (Z.eqb_spec (code_op here) 0) as [O0|O0].
    { cbn [dolen]. rewrite O0. reflexivity. }
    destruct (Z.eqb_spec (Z.land (code_op here) 16) 0) as [L16|L16].
    - (* [comment removed for export] *)
      cbn [dolen]. rewrite LC, L16, (proj2 (Z.eqb_neq _ _) O0). cbn [Z.eqb negb].
      destruct (Z.eqb_spec (Z.land (code_op here) 64) 0) as [L64|L64]; [| reflexivity].
      cbn [okn] in OK. destruct (OK (conj O0 (conj L16 L64)) (f_hold (fdrop f (code_bits here)))) as [E OK'].
      rewrite E. apply IH. exact OK'.
    - (* [comment removed for export] *)
      rewrite !(dolen_S_len k) by assumption. cbv zeta. rewrite LPRE_x, DC. xrw. rewrite Xdm1.
      rewrite (read_root DISTS dc (is_distbits s1) TD).
      apply dodist_cong.
      + apply (okn_root DISTS followD dc (is_distbits s1) TD). exact term_DISTS_nofollow.
      + destruct (LPRE_len x1 here f) as [R | ->]; [exact R|]. pose proof (InflateGarbBase.code_val_bound here). lia.
  Qed.

  Theorem fast_trip_cong : forall f, fast_trip x2 s2 f = fast_trip x1 s1 f.
  Proof.
    intros f. unfold fast_trip. xrw. rewrite LC, Xlm1.
    rewrite (read_root LENS lc (is_lenbits s1) TL).
    apply dolen_cong. apply (okn_root LENS followL lc (is_lenbits s1) TL). exact term_LENS_nofollow.
  Qed.
End Trip.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem FASTC : forall s1 s2 c d r, is_mode s1 = LEN -> CC s1 -> SEQX (chk_guard s1 r) s1 s2 ->
  WEQ (LOAD (inflate_fast (RESTORE (mkW s1 c r)))) (LOAD (inflate_fast (RESTORE (mkW s2 (cdt c d) r)))).
Proof.
  ltac2:(KReplay.run1z (kr_t_InflateIeqFast ()) [] "#<]#p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp'2p'3p'4g002KS10Q10g01OlS11g0041S12g01QJS13g009YS14Q!s9$RhS15f4O1g01TFS16O3g01U`S17f5!s<$W<S18g01XUS19f6f2O2f6f5O3Q10Q!sm$Q15f0O1Q16O3Q17f1O1Q18Q19f2f6O2f2f9!s|$Z3S1:g01[KS1;g01\fS1<g01^HS1=g01_fS1>f3f9f7O3O1O!sn$;Q1<Q1=Q1>f:g01aAS1?f9f8O2!sL,O2i202SQpB1120i212HC!s2$1i222Hm!s2$2f7!tz$!s%Eg01F]S1@g01bYS1Ag01c;S1BO1!sO5CCS1CQ1C!sr:@!s%'!s8+B!s/'!vX&g01dMS1DfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2f1f0OVS1E!wW,Q1DfV!t-mOV!xN'Q1DfW!t%mOVS1Fp+01BO2Q!s0%E!y}&!t<'YfX!t@kOVS1Gp+01DO2Q1Gf0O3Q1:!z//Q1DfZ!tAmOVp+0!tA%E!{F81Q1?!sI+FO2!sP0O2!{D%!sB$!z+:!z>8AQ!zx6Q!zsZ!wN&p+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+01\p+01[p+01Zp+01Yp+01Xp+01Wp+01!v7$Up+01Tp+01Sp+01Rp+01Qp+01Pp+01Op+01Np+01Mp+01Lp+01Kp+01Jp+01Ip+01Hp!vZ+p+01Ep+0!tx%Cp+01Bp+01Ap+01@OVS!sS$2OO2Q1HQ!y|%1!xl5p+01gp+01fp!ug~!ug{OVS1If0p+02Q!z-7Q1FQ1?!sG%R!z+$!sN,!s5%R!xt-@!yC:3!y'/2=p+02<p+02;p+02:p+029p+028p+027p+026p+025p+024p+023p+02!t<$1p+0!{F%op+01np+01mp+01lp+01kp+01jp+01ip+01hp!wbrOVS1Jf0O2Q1JQ1Dfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[!~}IOV!#3a6p+02>!vR~!vR~01YOVg01f3S1K!#7r9;S1Lf1!z69Dfn!v~mOVQ1?Q!|/$2iO2!tB,!#60,2f!z|:!#5+22Np+02Mp+02!sw$Kp+02Jp+02Ip+02Hp+02Gp+02Fp+02Ep+02!s]$Cp+02Bp+02Ap+02@p+02?p!xP~!xP5OVS1Mg01gQS1N!#>R59O2Q1MQ1Df~f}f|f{fzfyfxfwfvfuftfsfrfqfpfo!wcOOVO3g017jS1O!vi$6!s+$7Q1D!#3_$Op!vs~!vs{!#@p0!sS$Pp!uC~!uC{OVS1PQ1N!}W5O9S1QO2Q1P!#;,%!#;e,!y6i!#5K8f!#9]$p!vp~!vp{OVQ1K!#D&8O;S1RQ1N!#E;59S1S!#5[9p!#@%5!wBg!#5g%Rp+03=O2Q!tO,S1T!#5k'!#M5%36f_modepB012!#JK%Q1!v8$!#5a~!#5a{!}q0!u?&!#42~!#42}S1UQ1N!#<I59O2Q1U!yX&!}jof[!#7v%?oS1VQ14g01hoS1WQ!s%]2Q12O2S1X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!#LH&O2S1c!s;&d!s-&eQ1CO2S1f!s-&g!s>&h!s-&i!s-&jQ1BO2S1kg01iOS1lQ!s9$Q1lQ!sJ$!s/$h!s/'g!s/'fQ1C!s/$e!s/'d!sA'c!s/'!tn+!s4$a!s='`!s/'_!s/'^!s/']!s/'\!s/'[!s/'Z!s/'Y!s/'X!s/'2Q12!#3K+O4!x}$O4f~O4f}O4f|O4fzO4fyO4fxO4fwO4fvO4fuO4fsO4frO4fqO4fmO4flO4feO4faO4f`O4f^O4!t2$!v2~!v2|!~Z&P!v0$2O!s,%N!s,%M!s,%L!s,%J!s,%I!s,%H!s,%G!s,%F!s,%E!s,%C!s,%B!s,%!w3%2=!s,%<!s,%5!s,%1!s,%0!s,$1nO4O3Q!|`&0BAS1m!#4O/!#?C~!#?C~1nQ1QO2g01ioS1oO3!#]l$f|p!v|$3S1ppB1000Q1Vg009?S1q!sI$mg01jOS1rQ1nO1Q!sa+mg01koS1sQ16!s>&S1tO!#^l%fqp!w=$3S1u!s~+!s^+mMS1v!s^/w!s\&pp+02@O3S1x!s\5nmS1y!s\/z!s\&`!uo$O3!sY420JS1{!sY/|!sY&op+02?O3S1}!s\51iS1~!s\-2!#dk%flp!yT$3S21!s\53JS22!s\/!w%'kp+02;O3S24!s\54lS25!s\/6!sD'2fjp+02:O3S27!s;,ip+029!zb'Q12fhp+028O3S28!s8&gp+027O3S29O2O2O2!tF12g026IS2:Q12fdO2Q!s0$!yh$O2!t$-!s>%fc!sH/3!sH7b!sH/2!sH7t!sH/DO2O3S2;!sK,16g027aS!v{%=!s9$Vg01@JS2>g00AcS2?f0O2S2@g01@fS2A!#K{$8O2!z2'g029?S2B!ux$Q!s-$g02:Wf1O3S2CO3!s:%!v:$Q2CO3!yH'i241jpB11!wg3!tg&<5S2DO3S2E!uG$@Q1qQ2Af1g00@;S2Fg00MbS2GQ2Gg00@YS2HQ2Hg00A>S2IO1O1S2J!#RG&S2K!sc$!x5%!u3+!tj%fhf2!tv/8f2!tu,!t{'51i!t{$5!yd5=TS2L!yd/M!vi%Q2@Q!vP'7!tC4ef1!tC/5f1!tC0!t81!su3GO2O2S2N!sx0v!sx1F!sx5!xN$2?3S2O!#3_%!w6,@KS2PO3S2QQ29!s[%!{,%!s$?!#L/4!#7X%!#L0~!#L0~1R!#J,,Q1TO2f!#46$kQ1!#A3~!#A3~!#c|'!#<[$!#=4$!#AA2|O4f{!#AA5uO4ft!#AA%oO4fnO4fgO4fcO4fb!#A=$!t8$!#A9~!#A9~+02R!#?r$Q!s,%!#AG7!#A@%K!s,%!#AG>!#A@%D!s,%!#AG%?!s,%>!s,%7!s,%3!s,%2!s,%0!#A9+Q!#A41Sp+02Rp!|d~!|dvOVS2RQ1N!#rG4!#N]$!#AC'!zC$p!w8$3S2S!#5K,!#AA%Q1rQ2R!#A<'!#@|+tp!w/$3S2T!s\-!#@d&sp!wF$3S2U!sD-!#@L&c!u/$!#@L/!#@4&rp+02BO3S2V!sD,20Q!#@C-!#?M'np!xF$3S2W!sD-!#?5,mp+02=O3S2X!sA$1!s+$4Q!#8`$!#>c3!#=P%g!#=P-7!#=P$Y!sK3f!sK/6!sK%Z!sK3e!sK/5!#>d6w!sH/G!sm%[!tt$!#>Q%!#9o-;O2O2S2\!#9o/jQ!#>#0:!#>#/!#=z2!#=g/!#=,+<O!#;h2k!#=,0;!#=,4!#;n2!#<h6:!s~4h!#;n08!#<hOJ!uw%]!sx0y!sx1I!sx%S2^!s{/!so$O!{1%2QQ27!sC%O!#<SE!~t7Tp!~y~!~y{OVS2_Q1N!#~?4!~t6!tQ$PO3S2`!wW-!~t/_!~t6up+02EO3S2a!s\-wQ!#3'/!~e'd!tx$!~e2!#37-20Q!#M+-23!~e1!~G$2W!s+$!~>'24O!~8>h!||/8!}F'!~;%!}t5x!sT/H!}R%bQ!}R:!|P6!}O2;!}OW=!s}4l!}O1<!}OK!#3=1i!|D19!#JQ$c!}ALKO!}A$d!s{0z!s{1J!#G'7!}>$_!}>&!ux&O!}<D!#Fi9Up!}D~!}D{!#ks$!#y$7O;S2eQ1N!$0u4O9S2f!#ks=!$,2F!#e_^!#l#$2ep+03AO2Q!t[,!#Hu'!#5z0Vp!wf~!wf{OVQ1N!$5<4!#5w5!tN$RO3S2g!|5-!#5w,!v#+Wp!v+~!v+{OVS2h!#805xp+02HO3S2i!um-!#C~&wp+02GO3S2j!sD-z!#R3'!s5$!#Cr&vp+02FO3S2k!#4[,0!#8Q03Q!#D8/!#Cc$u!s+$x!s+$}Q2WO!#8B=k!#7l-;!#7l$l!sK3j!sK/:!sK%m!sK3i!sK/9!#CT6{!sH/K!sm%nQ!#9$9?O2O2S2o!#6@/n!#9'1>!#9'V@O!#9'2o!#9'0?!#CTX>!s~4l!#8?0<!#CTON!uw%p!sx0}!sx1M!#CT&q!s{/Q!#9<%h!#9<%!#Iu%O!#9<C!}X:Xp!}]~!}]{OVS2r!}X6yp+02IO3S2s!}X0!}g0zQ28!}I0!}g/20!#C7/23!}I1!#BV$VQ!}@0}O!}:>l!{~/<!#BV'!}=$!|v5|!sT/L!|T%tQ!|T:!{R6!|Q2?!|QWA!s}4p!|Q1@!#BVK!~?1m!{F1=!|@POO!|@$u!sx0~!sx1N!#BS<r!|=%!#Gk&O!|;B!#BQ9Yp!|@~!|@{!#BQ$!$<[7O;S2vQ1N!$LP4O9S2w!#BQ=!$F0P!#Be`!#B]%vp+03EO2Q!tg,!#B]$!#5,6Zp!wu~!wu{!$/J$!#5&1{p+02KO3S2x!#5&0x!#5&0!#o4-!#?M&zp+02JO3S2y!#590j!#590k!#593a!s+$T!s+$UQ2VO!#59=o!#4c-?!#4c$z!sK3n!sK/>!sK%{!sK3m!sK/=!#?M5!yZ$!sK/O!sp%|Q!#5z9CO2O2S2}!#3=/r!#5}1B!#5}VDO!#5}2s!#5}0C!#?PXB!s~4p!#5<0@!#66OR!uw%~!sx/!}J$!s{1Q!#?S%30!#6<5!|d+[p!|i~!|i{!|d$2Q!#Gs'O!#8JA!#IJ$p!|l1!#~A-|!}2020!#?E/23!|l1!|]%kQ!|c/2UO!|]>p!{F/@!#>p'!|`$!|A4p+01A!sW/P!{w$3!#fm$!{w6!zu6!{t2C!{tWE!s}4t!{t1D!#>sK!}b1q!zf1A!{cPSO2O2S32!{c3C!s{1R!#>v;!{`+\p!{e~!{e{!{`+U!{`E!#A&;]p!uu~!uu{!#A&$!$Vg7O;S33Q1N!$f\4O9S34!#A&=Op!$c1l!#A>N!#A6$33p+03IO2Q!ts,!#A6$!#W$&~p+02NO3S3!{z/z!#g`/1|Q!sD/20!#4z03Q!#>h/!#4k$s!s+$i!s+$jQ2kO!#4k=s!#4:-C!#4:$6!sK3r!sK/B!sK%7!sK3q!sK/A!#>J9D!sK/S!sp%8Q!#5Q'!$-#2!#5@1F!#5@VHO!#5@2w!#5@0G!#>6XF!s~4t!#4T0D!#5QOVO2O2S39!#5Q2F!s{1U!#>6&:!#5T>_p+02^p!~l~!~lv!#5T'k!#5TF!|8%!#Gz-|Q!#~T-20!#>R/23!|G1!|8%yQ!|>/2jO!|82!$:d$!{w%!{X4p+01E!{6/T!{6%!sZ$!#=a6!zH6!{G2G!{GWI!s}4x!{G1H!#=aK!}51u!z91E!{6PWO!{6$<!{63G!s{1V!#=aD`p!{8~!{8{!{3+j!{3C!#=_;ap!us~!us{!#=_$!$mP7O;S3=Q1N!$}E4O9S3>!#=_=!$y~~!#=sJ!#=k%=p+03MO2Q!u#,!#=k$z!#lk/1|Q!#pz-20!#4J03!#=k0!$1},}p+02MO3S3?!s;$p!sG$xQ2yO!#4J2[!#4>1fv!#4;-F!#4;$@!sK3u!sK/E!#==9H!sK/W!sp%AQ!#5,'!#|92!#4t1J!#4tVL!#4t3{!#4t0K!#4tK!$0B0x!#3w0H!#4tOZ!#4t$B!#4t2J!s{1Y!#=+&C!#4w>cp+02bp!~9~!~9v!#4w'y!#4wD!#]`+!|y'2SO3S3D!{p1`!{p0!|#0!#<X$!vX$!{g+2x!{a4!$-Y$!{g$!{H4!~]$!z~/X!z~%EQ1!#=,8!z86!{72K!{7WM!s}4|!{71L!{7LdQ!$800!zo>[O!zo$F!zo3K!zo1Zf1O3S3G!#<h@dp!zt~!zt{!zo+x!zoA!#<f;ep!uq~!uq{!#<f$!$~[7O;S3HQ1N!%/659S3I!#<f=!%7z~!%7z:!#<z>!#<r%Hp+03QO2Q!u3,!#<r$!#4',!vH$UO3S3J!#4'/!#4:/3!#=;0!#<u+!tb'2QO3S3K!sD$`!s+$SQ35!#4=3n!#411fz!#4--J!#4-$L!sK3y!sK/I!#<x9L!sK/[!sp%MQ!#4x'!#v^2!#4g1N!#4gVP!#4g2!w^%!#4j/O!#4jK!$%i0|!#450L!#<{O^!#52$N!tj3N!s{1]!#<{&O!#52>gp+02fp!~N~!~Nv!#52&!#Dl&!#52<!#R_$!{2'!si$TO3S3P!{e0!{t0!#Rq$gQ1VQ!{Y+!#eh$!{S0!$$m$!{Y$!{:4p+01M!zp/\!#j,'!#<g5!z#9!{%2O!{%WQ!t$7A!{%1P!{%LuQ!$1I0!za>_!za%Q!tJ3O!za1^!#RTDhp!zc~!zc{!#<j'S!z^?!#<h;ip!uo~!uo{!#<h$!%'Q7O;S3RQ1N!$F~4O9S3!%3U>!%Mx~!%MxN!#<|6!#<t%Rp+03UO2Q!u?,O2f0!#3~/!vE$VO3S3!$6b0!s50!#Ij$J!s+$P!s+$DQ2g!#3~3|!#3r1f~!#3o-N!#;a$U!sK3}!sK/M!#<S9P!sK/_!#4a0!#t;5!#4P1R!#4PVT!#4P6D!#4P0S!#4PK!#~l3A!#3v0P!#<VOb!#4s$V!s{3R!s{1a!#<V&W!#4v>kp+02jp!~<~!~<v!#4v'g!#4v@!$ew+!|d'2WO3S3X!{E4T!{K03D!{E3!#~?%!{K$!{+4p+01Q!zb/`!{T%Y!ze,!x01!yt9!zv2S!zvWU!t$7E!zv1T!zvK32Q30!zSJc!zS%Z!tJ3S!zS1b!#<HDlp!zU~!zU{!#D$'D!zP=!#<F;mp!um~!um{!#<F$!$Z@7O;S3[Q1N!$@s4O9S3\!#<F=!%cT~!%cTb!#<Z-!#<R%[p+03YO2Q!uK,!#<R$!#3|,!vL$YO3S3]!#3|3]Q!#R0-!y`$XO3S3^!sD$XQ3T!#4638!#4&5C!#4&-R!#4&$_!sN6B!sN/Q!#<[9T!sK/c!#<[1!#s54!#4c1V!#4cVX!#4c6H!#4c0W!#4cK!#}93E!#410T!#<[Of!#5-$`!s{3V!s{1e!#<[&a!#51>op+02np!~Q~!~Qv!#51'T!#51>!#Z>3K!tV$O3S3b!{R,3^Q3X!{:4;!{@,!zv8U!zQ/d!#Qi>!y`9!zb2W!zbWY!t$7I!zb1X!zbL<Q!$+O0!z?>g!z?%c!tJ3W!z?1f!#<GC3!su$!zA~!zAx!z<+X!z<;!#<E:31!uk~!uk|!#<E$!$T$7O;S3dQ1N!$<64O9S3e!#<E=!%vF~!%vFlp!#<Y/!#<Q%dp+03]O2Q!uW,!#<Q$!#3t0!yC$\!#:o,!tR'2[O3S3fQ1VQ3bQ3]!#4'3A!#3w5G!#3w-V!#<?$g!sN6F!sN/U!#<?9X!sK/g!#<?1!#rg4!#4[1Z!#4[V\!#4[6L!#4[0[!#4[K!#|L3I!#4%0X!#<?Oj!#4~$h!s{3Z!s{1i!#<?&i!#5%>3p+032!~K~!~Kw!#5%'b!#5%<VQ!#{W$!z]%!z;8Y!yn/h!#;\>!x}9!z#2[!z#W]!t$7M!z#1\!z#LFQ!$'#0!y\>k!y\%j!tJ3[!y\1j!#;\D4!y^~!y^|!yY+f!yY9!#;Z;5!ui~!ui|!#;Z$!$NL7O;S3kQ1N!$:14O9S3l!#;Z8IQ1?Q3kp+03aO2Q!sM,!%+m'!|u-K!|u/Z!#8Z$m!}K$m!}K6J!sT/Y!#8`9\!sK/k!#8`1!#nZ4!}_2^!}_W`!}_7P!}_1_!}_L!#x13M!},1\!#8`On!~&%n!s{3^!s{1m!#8`&o!~,?7p+03!{Q~!{Qx!~,'!uw$p!#B'%2^!v`'O!#8m6M!zB<]!yu/l!#8g>!y+9!z-2_!z-Wa!t$7Q!z-1`!z-LQQ!#~k0!yc>o!yc%p!tJ3_!yc1n!#8gD8!ye~!ye|!y`4P!st$!y`9!#8t;9!uv~!uv|!#8t$!$IU7O;S3qQ1N!&/d59S3r!#MP=!&7^,p!&@\vp!#Mx{!#MV%qp+03eO2Q!u],!#;+6N!#3:-]!#;+$sQ1VQ!s+%!sT2`!sT/o!#:_1!#lq4!#3W1b!#3WVd!#3W6T!#3W0c!#3WKV!#4I4!~}0`!#:_N3!|[$S3t!s{3b!s{031!#:_&u!#3}>;p+03:!}<~!}<w!#3}3S!st$!#3}:!yg4O!yg/^!#Am9a!sK-30!#:v>!yC9!zE2c!zEWe!t$7U!zE1d!zELZQ!#}30!yz>3!yz%v!tJ3c!yz12!#:vD<!y|~!y||!yw4T!st$!yw7!#:t;=!ut~!ut|!#:t$!$GW7O;S3wQ1N!$4K4O9S3x!#:t=!&:g7p!#;0~!#;0j!#:t%wp+03iO2Q!u],O2f0Q3Y!#3>5!&%[-33!#:L1!#jv4!#3,1f!#3,Vh!#3,6X!#3,0g!#3,K!#t'3U!#:L0d!#:LO6!tj7f!#3M05!#3MD?p+03>p!|f~!|fv!#3M3W!st$!#3M8!y_4!%oj-34!#9w>!xn9!yp2g!ypWi!t$7Y!yp1h!ypLcQ!#zO0!yM>7!tG7g!yM16!yME@p!yR~!yR{!yM4X!st$!yM5!#9r;Ap!ur~!ur{OVQ!#6u$!$D[:O;S3yQ1N!$1}4O9S3z!#9x<!&gt~!&gtOp!#:4S!#9x%yp+03mO2Q!u],!#Mn6!%|o-36!#9r1!#i44!#3$1j!#3$Vl!}_7\!#3$0k!#3$K!#q^3Y!#9r0h!#9rO:!tj7j!#3K09!#3KDCp+03Bp!|f~!|fv!#3K3[!st$!#3K6!#9K8!xG9!yI2k!yIWm!t$7]!yI1l!yILjQ!#w[0!x~>;!tG7k!x~1:!x~EDp!y'~!y'{!x~4\!st$!x~3!#9I;Ep!up~!up{!#9I'!$A^FO;S3{Q1N!$/54O9S3|!#9U=!%rf7p!#9i~!#9ij!#9U%{p+041O2Q!u],!$-u$!#90$!#p:4!~e2m!~eV30!}D7`!~e1o!~eL!tr4]!#900l!#90O>!tj7n!#300=!#30DGp+03Fp!|M~!|Mv!#303_!st$!#304!xH<1!v\7a!xH030!xHLpQ!#w&0!w}>?!tG7o!w}1>!w}EHp!x&~!x&{!w}4`!st$!w}1!#8,;Ip!un~!un{!#8,'!$=FRO;S3}Q1N!$'l4O9S3~!#89=!%kE<p!#8M~!#8Me!#89%}p+045O2Q!u],!#89$!~%93!|`7c!~%12!~%L!#nr3a!}R10!#7KOB!tj622!sx1A!~LEKp+03Jp!{k~!{kv!~L4c!st$!~L3!w@+vQ!#rf0!vu>C!vu73!vu1B!vuELp!vz~!vz{!vu4d!st$!vu/!#6A;Mp!ul~!ul{!#6A'!$LuUO;S40Q1N!$%<4O9S41!#6D=!%eVAp!#6X~!#6X`!#6D$40p+049O2Q!u],!#6D$M!|^55!#6A6d!|^13!#5OOF!}X76!sx1E!}XEOp+03Np!zy~!zyv!}X4g!st$!}X1!vR6G!vR77!vR1F!vREPp!vW~!vW{!vR4h!st$!vR,!#5&;Qp!uj~!uj{!#5&'!$4;UO;S42Q1N!#{J4O9S43!#5&=Cp+!&\3~!#5>}!#5&%2p+04=O2Q!u],!#h2$!|Y3!%fa/c!|M,H!|MESp+0!%1b$!yp~!yps!|M4k!st$!|M/!u\1Tp!ua~!ua{!u\4l!st$!u\'!#3%;Up!uh~!uh{!#3%'!$+HUO;S44Q!s=%!#az2fyfxO9S45!#3/=Gp+!&VD~!&VD$p!#3Cv!#3/%4p+04AO2Q!u],!#A3$!{i-Vp!y1~!y1{!{i4o!sy$!{i'g02AfS46Q1kQ12!s+$W!&~A&2f0!s4$!&~F$2f1!s4$h!s40g!s40!&~U$!s4'e!s40d!sP0c!s40!&~i,!s9'a!sG0`!s40_!s40^!s40]!s40\!s40[!s40Z!s40Y!s40X!s402!s4'f1i261pi271zn2001126000120127127!s:36!s:~!s:$1!s:yi281o!s?68!sgM91c!s?69!s:J!txN:1b!s?6:i2;1!'TY$;Q1!'1f~!'1f~!%7Q+4p+!'H?U@!'-36!'HM%;!s,%:!s,%6!s,%!'Hb$1n!s,%j!s,%i!s,%g!'2>~!'2>~!'2>'3X!u@$3W!s,%V!s,%U!s,%T!s,%!'2a$3!'2a$3!'2a$3!'2a$3!'2a$3!'M&$3!'2a$3!'2a$3!wi%3!wT%3!'2S$3!'L_$39!s,%8!s,%6O4fuO6!#78'2J!+#d$!#7'~!#7'~!#7'~!#7'70!#5m2!#6y~!#6y~!#6y6!s:68!sb^!#6os!s:6:!#6e~!#6e~!#6e,K!}?$!}W$!#6l?!'=d0!#6l>!'X;0!#6l%!'>/%!#6l$1o!s,%k!s,%!#6l%h!#6e~!#6e~!#6e+Y!u@$!#6l?S!s,%!#6lE!'BO$!#6l1!wT%!#6l&!#:w$3!#:i$!#6l&7O4fv!#6e/p!ti$3S47!#6j~!#6j~!#6j~!#6j%!#6\4!#6H~!#6H~!#6H~!#6H~!#6H~!#6H~!#6H%Lp+!'M5\!#6O7!#F6%!#6O0!#B'$!#6O&!'gd%l!s,%!#6O%i!#6H~!#6H~!#6H+Z!u@$!#6O?!#F6%!#6OE!#F6%!#6O0!wT%!#6O&!#:Z$3!#:L$!#6O&8O4fwO6Q!#66~!#66~!#66y!#6$~!#5l~!#5l~!#5l~!#5l~!#5l~2p!%Ri+4p!#5sA!#U'0!#5s>!#U'0!#5s%!#A2$!#5s&!'vY$1m!s,%!#5s%j!#5l~!#5l~!#5l+[!u@$!#5s?!#U'0!#5s>!#U'0!#5s%!wT%!#5s&!#9~$3!#9p$!#5s&9O4fx!#5l~!#5l~!#5ln!#5^~!#5^{!#5J~!#5J~!#5J~!#5Jr!%^M%4p!#5QA!#cV7!#5Q7!#cV7!#cH%!#5Q%!'jc$!#cH&!#5Q%k!#5J~!#5J~!#5J+\!u@$!#5Q?!#cV7!#5Q7!#cV7!#cH%!#5Q%!#9\$!#cH&!#5Q%:O4fy!#5J~!#5J~!#5J`!#5<m1!#5$~!#5$~!#5$~!#5$~!#5$k!%lT$!{r$!#5/?!#q_>!#5/0!#aq7!#qQ0!'xl$!#ac&!#5/%l!#5$~!#5$~!#5$+]!u@$!#5/?!#q_>!#5/0!#aq7!#qQ0!#9:$!#ac&!#5/%;O4fz!#5$~!#5$~!#5$R!#4r~!#4rS!#4^~!#4^~!#4^~!#4^r!%nl%4p!#4eA!$#FE!#4e%!#`/7!#oJ04!s,%!#_y%!#4e%m!#4^~!#4^~!#4^+^!u@$!#4e?!$#FE!#4e%!#`/7!#oJ0!#8p$!#_y&!#4e%<O4f{!#o<-I!tF%3S48!#4p~!#4p~!#4p?!#4b~!#4b?!#4N~!#4N~!#4N~!#4Nr!%ua%4p+!+V6~!+V6I!th$!#4N~!#4N~+03_!u@$!#4U?!#}/E!$4u>!#mP0!$4R%!#^[%!#4U%=O4f|O6Q!#4<~!#4<~!#4<3!#4-~!#4-'!#3r~!#3r~!#3r~!#3rr!&#o%4p!#3yA!#zYE!$2&>!#kV0!$AM%!+Hh%!#kV%o!#3r~!#3r~!#3r+`!u@$!#3y?!#zYE!$2&>!#kV0!$1_%!#]'%!#3y%>O4f}!#3r~!#3r~!#3r$!#3dY1!#3P~!#3P~!#3P~!#3P~!#3P/!&4F$!zB$!+UA~!+UAH!th$!#3P~!#3P~+03a!u@$!#3W?!#x=E!$/2>!#i\0!$-g%!#[S%!#3W%?O4f~!#3P~!#3Pv!#3B_!#3-~!#3-~!#3-~!#3-r!&8$%4p!#35A!#uyE!$+L>!#gb0!$+%%!#Y{%!#35%1!#3-~!#3-~!#3-+b!u@$!#35?!#uyE!$+L>!#gb0!$+%%!#Y{%!#35%!w1%1@!#31~!#31h!~{L!~g~!~g~!~g~!~gv!&=/%4p!~nB!#s`E!$%i>!#ek0!$%F%!#X<%!~n&2!~g~!~g~!~g/c!u@$!~n@!#s`E!$%i>!#ek0!$%F%!#X<%!~n&!+uI%A!~g0!v$'!~l/!s:%!~q0!s9&!~v/!s90g!s95!wQ%!s90e!s95d!s_5c!s95!wy-!s>'!#3378!#3GC!~w~!~w~!~w~!~wT!&F5%4p!~~B!#qyE!$#`>!#d<0!$qh623!~w~!~w~!~w/d!u@$!~~@!#qyE!$#`>!#d<0!$qh7!,%I%B!#qY%!uz%p!'9m%3W!$q]~!$q]D!#JP_!~2~!~2~!~2~!~2:!&QF$!xu$!~9@!#o]E!#}4>!#bT0!$m5624!~2~!~2~!~2/e!u@$!~9@!#o]E!#}4>!#bT0!$m57!,4\%C!#|e-!~,'S49!~0~!~06!}zL!}f~!}f~!}f~!}f:!&Qu%4p!}mB!#mQE!#zL>!#`j0!$hS75!}f~!}f~!}f/f!u@$!}m@!#mQE!#zL>!#`j0!$hS7!w1%1DO6Q!}T,C!}T1C!}T0C!}T0C!}T0C!}T0C!}T0C!}F:9!}FJ!}2~!}2~!}2m!&U0%4p!}9B!#k3E!#wd>!#^n0!$cq76!}2~!}2~!}2/g!u@$!}9@!#k3E!#wd>!#^n0!$cq7!w1%1E!#;r%Cp!%NQ%3TO3S4:!}Du!}6L!|z~!|z~!|zm!&\;%4p!}%B!#i#E!#u6>!#]%0!$_I77!|z~!|z~!|z/h!u@$!}%@!#i#E!#u6>!#]%0!$_I7!w1%1FO6Q!|h,!#E\^!$#ts!|F~!|F~!|F1!&e`$!w1$!|M@!#f^E!#rN>!#ZP0!$Zg78!|F~!|F~!|F/!%O1$!|M@!#f^E!#rN>!#ZP0!$Zg7!w1%1G!#O6-?!sT%3S4;!|XY!|J`!|6~!|6~!|61!&e5%4p!|=B!#cuE!#ou>!#XT0!$V?79!|6~!|6~!|6/!%HZ$!|=@!#cuE!#ou>!#XT0!$V?7!w1%1H!|6/<!sM%3S4<!|6K!|$L!{l~!{l~!{l1!&gT%4p!{sB!#aWE!#lj>!#VZ0!$Q]7:!{l~!{l~!{l/!%A~$!{s@!#aWE!#lj>!#VZ0!$Q]7!w1%1IO6Q!{Z,B!{Z1Bf0!{L8!{8~!{8~!{81!&lw%4p!{?B!#_%E!#ip>!#T`0!$L{7;!{8~!{8~!{8/!%;J$!{?@!#_%E!#ip>!#T`0!$L{7!w1%1J!#7~%Bp!%{K%3JO3!s8,!#88&Q1O!s8%3L!w>$!#8X&@p+03OO!'zF+2!sK$QO3S4=!s;,Gp+03VO3S4>!#Uh+O!u-%3S4?!s;,Qp!}c$3S4@!se,Vp!v&$3S4A!s;,Xp!~_$3S4B!#vd1Zp!vn$3S4C!sU,]p!w@$3S4D!s;,_p+03nO3S4E!s;,ap+040O3S4F!s;,cp+042O3S4G!s;,ep+044O3S4H!s;,gp+046O3S4I!s;,j!&?}$3S4J!s;,lp+04;O3S4K!s;,n!&2K$3S4L!s;+30p+04?O3S4M!s;,2!%~l$3S4N!s;,4Q1!tJ$O!&,,:4Cp+04B!sb$p+04@!t%$p+04>!tH$p+04<!tg$p+04:!u-$p+048p+047p+04!sl$5p+0!&$>$3p+0!&4Q$1p+040p+03o!vv$p+03m!w=$p+0!'Xv$j!wa$p+03h!x,$p+03fp+03ep+0!'kk$cp+03bp+03ap+03`p!{K$!&,,%!,+cW;S4P!&,,%!&'1KO9S4!-dL'S4R!&,E4!&s>~!&s>6p!'Uo]fDp!'a&,Q1?Q4Pp+04oO2S4SQ4!-g--!&8s&!s+~!s+7i2<:g_self_blkpB012<Q4;Q1O!{@&OQ12Q4=Q4>Q4?Q4@Q4AQ4BQ4CQ4DQ4EQ4FQ4GQ4HQ4IQ4JQ4KQ4LQ4MQ4NQ!{t%!x3~!x3~f!{X$S!{v'!x3,!w~~!w~Ii2=6g_bac!wt%!#8=,Ap+03P!#9+%!vq$Q!x'$!x$~!x$~!x$VfBp!#4x%!x$~!x$Wi2>6g_san!&,l$>!wz,Fp+03U!wz/V!wz$!ww~!ww~!ww?fAp!|v4!#9q+!ww~!wwQi2?6g_next!wq$!#AZ,Np+03]!wq&Cp+03^Q1C!wn~!wnvf@p!|dC3!sn$!wn~!wnci2@:g_distc!-e$&@!wl,Pp+03_!wl/`!wl$!wi~!wilf?p!#CL%!wi~!wi~!wc$A9g_len!wb+!#JZ,U!tv$!#5C-eQ12!w_~!w_Wf>p!|G4!#H,+!w_~!w_{i2B6g_bits!wV$!#PU,Wp+03f!wV/g!wV$!wS~!wSMf=!#LZ&!wS~!wS~!wS3i2C6g_hold!wM$!#S&$!#SD+Y!u$$!wR&!s=+3i!#Xv'!wY~!wYFf<!#Q5/!wY~!wY~!wY,i2D<g_window!#Lg'!#WH,\p+03k!|$/l!|$$!wG~!wG8f;p!{w&!#UV1!wG~!wG~!wA%E7g_w!#B@'!#[I,^p+03m!w</n!w<$!w9~!w90f:p!#Yi%!w9~!w9~!w95i2F7g_whav!#<{$!#_A,`!u5$!w3-40!w3$!w0~!w0$f9p!#]s-!w0~!w0~!w0/i2G7g_wsiz!w&%!#c0,!u4$1!w&/2!w&$!w#{f8p!#at3!w#~!w#~!w#%i2H7g_w!#@J'!#fn,dp+043O3S4T!v|,4!v|$!vysf7p!#eo8!vy~!vy~i2I6g_hea!#?o$!#jM,f!u@$!zm/6!vo$!vlkf!vI$<!vl~!vl~!vl4i2J7g_total!vg$!#my,i!uJ$!vg/9!vg$!vd^f5p!zO&!#mC@!vd~!vdri2K6g_dmax!v]$!#qC,k!uM$!v]/;!v]$!vZVf4p!#pw%!vZ~!vZ~!vZ4i2L7g_flag!#5i$!#t]+2m!uR$!vU/=!vU$!vRNf3p!#tK-!vR~!vR~!vR-i2M:g_havedic!#EF$!#wq+!uT%>!vO/?!vO$!vLFf!sU$A!vL~!vL~!vL5i2N6g_wrap!vB$!#zx,1!uY$!vB/A!vB$!v?>f!sZ$B!v?~!v?~!v?4i2O6g_las!yU%O!v9,3!/l$%OQ12!/SY&!v26f0p!#~>=!v2~!v2wi2P6g!/KQ+Pg02BC!-C2-!$$r~!$$rwp+03^OVO1S4UQ!/:q&4Gp+01XO4!x\$mg02CeS4VQ!sI,O!-_,%4!+{^%p+01Ig016XS4WQ1mQ1oO2S4XO1Q4E!#R/+o!y<&!y91!vY&Ep+04Dp!$+\~!$+\t!$+R'!'14UO;S4Y!$+R$!/_$M9S4Z!zP'!vgQ!#4|$!vg@!$2R$!vg1!#kt1!vg&!'w}$!#uL:!vd$!}&$!#zE+!vd,!#j%$!}&+2!'mO%4Yp+051O2Q!uX,O2i2Q!#jr$!#Lv'Qp+01FQ!ytQFp!yy~!yy{!yt+!'8/UO;S4[!yt&2p!yyJO9S4\!ytA!vg;3!ut$!vg@!#FY$!vg1!#ro1!vg/!yy<!vd$!#7}+!#gd$!vd+!#7}+!+b@'!yt$[p+052O2Q!uX,O2i2R!#vM%!yu+Rff!yr%1!'F%2k!'F%,3G!'F%+i!'F%6!sL$2FQ2H!s%'G!s/1G!s%1I!ta&!s$$S4]!s,%^O1S4_O1S4`O1S4aO1S4b!sA%c!t+$G!s~04^!sf'dO1S4e!s2%fO3S4gg02DBS4hQ12Q4!$Dy$2p-0f0g02D^S4ig02E;S4j!s;$Q4ig008cS4kQ4in!$J>&310000!s'$00S4l!sB'700030010126!s'$!vi$;S4mg00<hS4nQ4ff0O6!s~$2E`S4oQ4if0O2S4pi2S2H0pB212SS4qi2T1H!sg$Tg017QS4rQ4gO1S4seQ4s!/Ax$F?S4t!zU,Gp!~C~!~C{OVS4uO1!uG%G\S4vQ4uO1g02I9S4w!s3$!'SV<4Hp!uo~!uo{!#5&'Hp!'F=SO;S4x!#5&%4p!'EpIO9S4y!#5&@!vg;3!ut$!vg@!#Q-$!vg1!#|D1!vg72bp!$2X3!vg$!#F61!vg,!#<2+2Vp!+fr&?Q4xp+054O2Q!u[,!00d$iQ!|-/Ip!yG~!yG{OV!|'$Q4v!u?,Jp!uD~!uD{OVS4zO1Q4wQ4z!~2%!uL1Kp!uQ~!uQ{OVS4{!uL&{O1!#4V;Lp!uX~!uX{!#4V'!&},$p+!-$EMO;S4|!#4V%8p!'S\IO9S4}!#4V@!vg;3!ut$!vg@!#Is6!#|_1!vg7!$6i6!vg$!#4j6!vg$!#Iv3!#4V%|p+058O2Q!u[,O2f0!{l0Mp!yD~!yD{OV!{i%!u<+Np!uA~!uA{!#6i&1VQ2>Q2!tG$EO2Q2!tL$!tt$F!'ou'!sJ-D!sJ+D!sJ04r!#[q'4FQ2?O3O1Q2!uP$!un$G!#Gp&!s8-!+'{/!sD,0Q2F!#GF$3!'{y>!$Ut$Op!wH~!wHv!#3m'!&Q$$p+!,wJMO;S4~!#3m%!#VQ$p!'`_DO9S50!#3m@!vg;3!ut$!vg@3!ut$!#4%5!#yI+!#Vv;!#Am6!#4%64!#O~'!vg$!#O~%!#3m%~p+05<O2Q!u[,!'n6$!zr-GO2S51!zu&!u6$H!{A-!s@1I!{77I!{71!v'$J!{7/!s8&!{7:3!{73!|a1H!|a+H!t#&!tP5J!tP1!wZ$K!tP/!s8&!tP:4!tP/!|_<Tp+04Sp+04Rp+04Qp!|s~!|sl!|_+!,D'7p!|s@O;S52!|_&!#`F<p!-nX19S53!|_A!vg;3!ut$!vg@3!ut$!|s6!#x6+!vg7!$;W6!#Kb@!#`k+!#Kb%!|_%52p+05@O2Q53!|_<J!zp+!u-$L!zp7M!zp1!uf$N!zp/!s8&!zp:7!zp1!t&1N!t&1!vo$O!t&/!s8&!t&:8!t&,!{r<Xp+04Wp+04Vp+04Up!|-~!|-l!{r+!#oZ0!,_8GO;S5!'tG%!#bSM9S55!{rA!vg;3!ut$!vg@3!ut$!|-6!'qA+!vg7!$4F6!#F~@!#sz+!+IR,?Q54p+05DO2Q5!'tZ0!zJ/P!zJ1!u=$Q!zJ/!s8&!zJ:;!zJ/O!#az&I!#bm$!'uj,4\p+04[p+04Zp+04Yp!zc~!zcN!#x>$!z`8!#E9$!|n:]p!uJ~!uJ]!#}d$!}+8!|k+!#y`5!,K{C;S56!|k&!#P_Fp+02AO9S57!|kA!vd;3!uq$!vd@3!uq$!vd1!'{G1!vd7!'{G6!}+4!vd,!#^m+!$Nb%!|h&6p+05IO2Q5!0oW/U2WWpB112Ui2V6f!$ls+!+/I/!{m~!{m[p+04=!}q'p!#7U:OVO1g02JPS58p+02\g00ObS59!y%$g00C>S5:g00DUS5!vS$G!#lc&H!#mH%S5<O1S5=O2O1O2Q!sL%FQ5:!s1&A!ye$!sD'9!sD2E!su-!s%/JO1S5>!wN&1S5?!s,%@!sn%p!vi6g00S7S5!u~$GO1Q!s0%FO1!#4~';g0010S5BQ!uc%]!t]&I!t],HQ!u?2G!sB,!{j$F!u?0!sD-FQ!tk/!{@3!t\&H!tf+G!tf/Q5B!ya,^p!#4;e!}{,!ypk!ya/!#>G7OVQ10!u=,_p!uB93!tO$!uB@!#<w+!#4?+!+/:1!#F#;!+/:1!uB$!$?7-!u=/?p!#<z5!u=$g004OS5Cg005jS5Dg02KkQ5CQ1W!s+$AQ1!'tE$AQ1!xb$S5EO1S5FO2S5GO2S5Hg02LJS5If4f2!0uL$mQ5Hg00UmS5Jg00BaS5Kg02MiS5Lf0!}>$OCS5Mf5!yx%Kg00E2S5N!sC&P_S5O!sC%O2g02R:Q5CQ5Gf0O3S5Pg02RYS5Q!s;%Q1l!s/$Ff0g02S8Q5EO1O4S5RO3S5Sn!#v@&20000Q!s\52g00\>Q5E!%<5&!u`%f1f0O4O2O4O3S5Ti2W1xi2X2f'i2Y4modei2Z3msgn0112W00021112X3012X12Y12Zi2[1fpB012[!t:$HpB112[S5Ug01H1S5Vp!#M/&Kp!#:<'Q2?!s%%g00nWS5WQ2?!$eP$^O9!sn$9Q59g02SZS5XQ2FQ5>O1S5Y!ss$!0pw$KO!#{V1HQ5<!#3i&O1S5ZO2Q12!st$DQ5HQ5If6f4!x+,Q5JQ5KQ!wu%Q5Mf7!wp&Q!wk%Q5O!s9%O2Q5PQ!w,5T!v5=!v0'Ug02T7!v8%!tX07f5!xX%[!t[:8!t[58!t[b!tM-8f6!tM%\!tM:9!tM59!tM=S5]!tP@S5^!tS,1O!tV$\Q5DQ14!tK$DQ5Hf0Q!slB!u5,9f!+R;$!u29:!u25:!u2?_!tD@O3!u1&4W!t;$^O2Q5[g02U9f6f5f8f7Q4WQ1@g02V`!w~&4WQ12g00TR!s72hd!s72VK!s72bo!s712X=!s72YZ!sY2WhS5!tH0!|N%Q5XQ!|A%P!|A%NO2Q5ZO2S5a!#J`&f2Q5aO3S5beQ5bg02[7g02[WS5cO1g02\CQ!s0'cQ12!s0$]A!s0+_g02^CS5d!s8'^nS5eg02_MS5fQ5fg02_mS5gg02`MQ!sN&Q5eQ!sD$Q!s?$a1!uN%a\S5h!#Ki,O2g02b?Q!s;&?O2O4g02bfO7O6g02cF!sw,g!sS$chf0f2Q4X!uS$mg02dZf0f2O!$>^$dg02eF!ss%f1O3O4i2\4__ffpB212\i2]8__varmap!s8$]i2^5__wit!s5$^!vR%!#MY'2?O3Q4!,0o%f0i2_7__arith!sU$_i2`6heq_NN!s6$`!#O?'Q!wu%!#OA%ep+01CfCf?f;!x-$Cg02eeS5if6!xB+Cg0132S5j!s:%fOfKfG!x\'Ag02gFS5k!sC$!xu-Ag02hgS5l!s?'f0OIO!$/t$[O5!}6$Uf0f3!#P,$5Uf4Q5UQ1:Q1>g02jIS5mQ10!#;p%5FQ5mg02kdS5n!#:M%3f5!s0$R!sz%S5of4O6S5pQ1W!s`$1Q5mQ1AQ5E!s8+O2S5q!%]t%!#:''Q!s9%A!u-$!s1$l!sf&!0oi%4lp+04kp+04jp+04ip+04hp+04gp+04fp+04ep+04dp+04cp+04bp+04ap+04`p+04_g00Q[S5rg02m:S5sg02nYS5tg0308S5uf5Q5;Q5L!1<u$31US5vg00IGS5wf5!#Ck%!$5s&S5xO2S5yO2O2S5z!#Dk$Q5wQ5z!sd$25S5{Q5yQ5!/&4$!um$|g00>?S5}Q5rQ5|O1Q5A!sZ$|!wf%O2S5~O1S60!s<$!s1$1p!#R&l!#Ah-!#Dp7!#Q='lQ5L!tO&2Q5:Q1m!w`$KQ62Q5Mf?!y}$59Q5=!um$!s8$Q6!+qQ$5;!s=&!sR-O2!#6v,101!vB%US63!t4&4Q5N!s1&5!t?15Q5O!t?-@!t-$!s8$Q65!t?+!s=$!sR-!t?5p!#yw5f0O!%X]&!z''!v;$!y~`p+04^!xP$sQ5tQ5uf4!yo&4O1Q5vQ5w!s0%xO2S66!xe$67!yX,67O1Q5{Q66!yS/68Q!yN%68!yN+68!yN+69O1S6:!s<$!s1$;p!#R&l!yN/!#K;7!yN+kQ5L!tO&<!x51<Q5Mf>!yN4>O1Q6<!yN2!sR,!x55Q63!t/&=Q5N!s1&>!t:1>Q5O!t:-!yI'!t:$>!yI2!sR,!yI9!%<k7O;O4n101128!#>t&Z01!%tA2Y128!yr/!#Me%!ydVp!#N:0!ys01!ys&1!ys+1!ys+!0+>$6@!ys-@!ys&?!ys0A!ys'A!ys,A!ys,BO1S6C!s<$!s1$Dp!#Xhl!ys/!#Qy7!ys+h!ys$!tO$E!x_1EQ5Mf;!ys4;O1Q6E!ys2!sR,!ys:!t/$F!ys$!s1$G!t:1GQ5O!t:-!ys'!t:$G!ys2!sR,!ys9!$<g52^O;O4i2a2mm!yy%a!yy'601Q1>f1f0!#`|%!#kFL9O3S6Hi2b1s!zd&W!%k#&b!&7O+W!zx'[12aS6If2i2c3w_si2d3w_ci2e3w_rn0112500013012c12d12eS6JQ5mQ11Q6If1!sI:KQ1N!{r$2Q6Kf9i2f8ic_inputi2g:ic_next_ini2h;ic_avail!s5$i9ic_outbufi2j;!sP'outi2k<!sQ+!s6$l;ic!$rl$!sa$m<!s5+!sE$n8ic_adleri2o<ic_data_typei2p6ic_!#RR&!u6$;012f12g12h12i12j12k12l12m12n12o12p!uH,8!s^Z6!s^Z5!s^R0!s^$JfFi2q7is_!#U<$r7is_lasti2s7is_wrapi2t;is!$kv'i2u8is!$oS$i2v7is_dmaxi2w8is_checki2x8is!w/%i2y7is_headi2z8is!$~x$i2{!s2$sizei2|!s2$havei2}!s2$nexti2~9is!%7w%i30=!s3+_blki31!t#$oldi327is_!s~$339is_lengthi349is_offseti358is_extrai36:!sL%codei37;is!%KC'i38!sC&!sw%9!sC'!s5%:8is_!s^&;7is_nleni3<!s=$disti3=7!vN&i3>!sH$exti3?!vz$ensi3@!vz$orki3A!vT$odesi3B7is_sanei3C!uG$acki3D6is_wasi3E;is!%`e'i3F:is_req!wk$3G!s4&bits!xz,V012q12r12s12t12u12v12w12x12y12z12{12|12}12~13013113213313413513613713813913:13;13<13=13>13?13@13A13B13C13D13E13F13G!ys,E!tW~!tWH3Q12Q5mQ13Q6If0!#4:9Lf2i3H7ir!wp&I7ir!x-&J6ir_puti3K7ir_lefti3L!sF$!z7$M7ir!z7&N5ir_ini3O6ir_outi3P6ir_ret!tF,9013H13I13J13K13L13M13N13O13P!t~&6L!#64-!sXJ0!sXJO9O3Q1>Q!#O63Q!#O1,0Q!#N}$!#Nz5!#Non3Xp!#A1B3Qp+04_Q60Q61p!+pU3!#FK6!+pU64Qp!+pU0!#Ln2!#t7+!+pX%!#Ln,!#Lf7!#F>9!#Lf7!#F>;4Q!#LQ7!#F-9!#LQ7>!#LQJ5X!#LQR3!vq$!#Ek?3Pp+04^Q6:Q6;p!+u73!#DG6!+u76!$3|+!#l{%!#K,23;p!#l~0!#K,,!#J}7=!we4=!#J};=!we;=Q!#Jm7=!we4=!#Jm;=!#JmJ5Wp!#Jm{3Tp!#JmB!|f$4[Q6CQ6!wb$!w2$Hp!+z9%!#}p;!+z91!$/v+!+z9%!#II2!$Oy+!#}s%!#II,!#IA7:!x74:!#IA;:!x7;FQ!#I17:!x74:!#I1;:!#I1J5Tp!#I1&!#I'56H!#HCLMf2!#:O9N!#H-&M!#H-;O!#H-,Of9!#E+WO!#FDYO!#FDYO!#FDYNfF!#A$~!#A$LN!#A$~!#A$TM!#A$;P!yq/!#?HGP!#?zSP!#?zOO2i3Q2F2pB013Qg033of2f8f6f4f3Q5C!#q,&!#rY-0O3Q!#qlB2!#iZ%6!#@z'p-0!#@z+2f4Q5of3O6!#@n$!$sk$!#@n/!s9&!0L1$2f1g00:3S6QO3!s8-;MS6RO3O2S6Si3R2mdi3S2o!&?j23R13SS6TQ4k!#84-0!sH$S6U!~{3[128Q5pQ5G!#C1+!u>-f0Q!sZ:1:!#Ck7!&S'%!#CYdop+04np+04mp!#kYX!#CY'!$,';!#c5Q!#9a-!#\R7!#9a'o!#CY8B!#9a3B!#CY;B!#CYQB!#9a3B!#CY;B!#9a<!$M<02f!#CY:!w``p+04a!#CY'!$4%h4P!we/!#a47!we+n!#CY8A!we4A!#CY;A!#CYQA!we4A!#CY;A!we=!w`-p!#Ch'!#CY_!#n=e!#CY&!#lq~!#lq:!#CY7!#MQ9!#CY7>!#CYQ!#MQ9!#CY7!#lY\!#e^<!$H/Ap!'tf+9O3S6V!#D<LW!#D<;X!#D<&W!#D<;Y!#D<,Y!#D<YY!#D<YY!#D<YY!#D<YX!#D<~!#D<NX!#D<~!#D<TW!#D<;Z!#D<SZ!#D<SZ!#]8d!#@K~4kp+03[p!#6gB!#SQ%!#\~+Pp!,Nd-!$RC;!,Nd1!$FP+!#XS%!#@K2!#ST3!#@KB!#;d9!#@K7A!#@KQ!#;d9!#@K7A!#@KJ5[!#@KR3!vq$!#;I?3Sp!#@K/!,SF1!#;I6!,SF64Sp!,SF0!#@K2!$K5+!#X6%!#@KB@!we4@!#@K;@!#@KQ@!we4@!#@K;@!#@KJ5Zp!#@K{!#b7N!#\~&!#b7~!#b7:!#@K6!#b79!#@K7=!#@KQ!#b79!#@K7!#b7\!#\~0!#?hM[!#?h;\!#?h&[!#?h;]!#?h,]!#?hY]!#?hY]!#?hY]!#?hY\!#?h~!#?hN\!#?h~!#?hT[!#?h;^!#?hS^!#?hS^!#\~ST2MDpB113Tf0!#?l%6U!#?^%6U!#YZ2!#@#41!#@#Q!$zs$1p+050p!#Y[X!$7v/8Q5;Q5Lf8!$7v'8!$7v'!0-u$6`Q!$7v+`!$7v%_!$7v/a!$7v&a!$7v+a!$7v+bO1S6c!s<$!s1$dp!$9pIp!#QCD!#7S-!#QF7!#7S&32Q5L!tO&e!#6W0eQ5M!$fX$32!$ev%^Q!$ev']!$fX'S6f!s:&\!sE,Wp+!0<q$!sG$g!sf&!sG-[!$f^'S6!wQ$!w[3!$fW%]O!$fa&\!$fa-S6iO1S6j!#9H-6jQ6e!#9D1eQ6j!#8<6S6kQ63!uo&lQ5N!s1&m!uz1mQ5OQ!t9%n!#9W-6nQ6m!#9S1mQ6n!t99op!&D65!#CJ9!{'ap+04d!{007!{0&7!{0+7!{0+p!zG%q!{0-q!{0&p!{00r!{0'r!{0,r!{0,sO1S6t!s<$!s1$up!{'hp+04S!{0/!#YK7!{0+1!{0$!tO$v!x41v!{0,1!zH&]!zH,\!{0-w!z\,!sE'Vp+!/Kq$!sG$x!sf&!sG-Z!{0-yp!#3`7!z~+!s0%[!{01zO1S6{!{00{Q6v!{02vQ6{!#AJ83!ul&|!{,$!s1$}!uw1}!{,$!t6$~!{,0~Q6}!{,2}Q6~!#AV:!z}-p!#Fv'!#Fg_!#eE~!#eE~!#eE=!$ud%n!y@&Z!y@,Y!z$,70!s:&X!sE,Sp+!0aw$!sG$!zh'!sG-W!z$,72p!#m06!yv%Y!z$+X!z$073O1S74!z$/74!#Ma674O!#M]MQ!s~%5!yp/75!#M]675O!#f~X!#am<!%',KO9O3S76!#I'6S77!#Ho:78!#Ho%77!#Ho:79!#Ho+79!#HoX79!#HoX79!#HoX79!#HoX78!#Ho~!#HoM78!#Ho~!#HoS77!#Ho:7:!#HoR7:!#HoR7:!#aY\!#HJ}3^p!#7~B!#Wv%Q6cQ6dp!-1@3!#>y6!-1@64Wp!#\x0!#F~2!#Wy3!#F~,!#Fv?6fQ6gQ!#Ex63W!#ExA7;O1S7<!#6l/<!#Ex67<!#De77=Q6lQ!#Eh7!t%%>!#6o/>!#Eh67>!t%9?p!#Eh35^!#EhR3!wZ$!#=I?3Vp+04dQ6tQ6up!-6c3!%-O;!-6c1!$E43!#DD23!wF$!#f}'3>!#DD,!#D<?6wQ6xQ!#C>63V!#C>A7@O1S7A!xN0A!#C>67A!#<<8|Q!#C-7!s~%B!xK0B!#C-67B!#C-H5]p!#C-{!#h$~!#h$~!#C--70Q71Q!#B063S!#B0BCO1S7D!xr0D!#B07D!#B0P!s~$E!xr0E!#B07EO!#hcX!#B0/!#AM:F!#AM;G!#AM&F!#AM;H!#AM,H!#AMYH!#AMYH!#AMYH!#AMYG!#AM~!#AMNG!#AM~!#AMTF!#AM;I!#AMSI!#AMSI!#c>Q!#c8%1!%%`&!#A:+6T!#c:<!#Ac21!#Ac?3!#c4c!#Z}/9!~l$Lf9!#Z}'9!#Z}&7!2:t$7KQ!#Z}'7K!#Z}$7J!#Z}-7L!#Z}%7L!#Z}'7L!#Z}'7MO1S7N!s<$!s1$Op!$u~Np!#T4?!#7k-!$5T7!#=_'3Q5L!tO&P!#60/7P!#=g+3!#S;%_!#S;+^!#S{,Q!#cC+!sE'Xp+!01J$!sG$R!#[e7!#S{'!tp$!w[3!#8g%^!#8q']!#8q0TO1S7U!#8q/UQ7P!#8q07PQ7U!#8q83!ul&VQ5N!s1&W!uw1WQ5OQ!t6%X!#9%/XQ7W!#9%07WQ7X!#9%:!%^<02j!#D?:!#k3e!#Ig&!#ig~!#ig:6eQ6k!#H&%!#er8p+02h!#AfN!#W8-!&E+'!#WBB!#W8$Y!#<i8Z!#<i;[!#<i&Z!#<i;\!#<i,\!#<iY\!#<iY\!#<iY\!#<iY[!#<i~!#<iN[!#<i~!#<iTZ!#<i;]!#<iS]!#<iS]!#W8f!#<Hh3_p!#4IB!$ou%Q7NQ7Op!-aL3!$f5;!$0&6!#L&-!#:|2!$ox3!#:|,!#:t?7QQ7RQ!#9v63X!#9vB^O1S7_!#9v/_!#9v7_!#9v77VQ!#9f8!s~$`!#9f/`!#9f7`!#9fH5_!#9fR!#\O~!#\Op!#Zj'!#Yp8!#9fR!#9':a!#9';b!#9'&a!#9';c!#9',c!#9'Yc!#9'Yc!#9'Yc!#9'Yb!#9'~!#9'Nb!#9'~!#9'Ta!#9';d!#9'Sd!#9'Sd!#NnX0!#8u-!#8p$!$gZ'2Q6QO3S7e!s6,RO3S7f!&4T%!#j$9!#9[$1!#49/4p+055p+0!%~4$!#O/Z!#N}/;!#N}%;!#N}';!#N}'!0h:$7h!#N},h!#N}%g!#N}/i!#N}&i!#N}+i!#N}+jO1S7k!s<$!s1$!td$!$]VFp!#HTD!#5]-!#|@7!#5]'5Q5L!tO&!#iH07m!#;/+5!#N=%a!#N=+`!#N},n!s:&!#OD,Zp+!04R$!sG$o!#Oe7!#N}'pp!w[6!#;{%`!#<,'_!#<,0qO1S7r!#<,/rQ7m!#<,1mQ7r!#;,6S7sQ63!uo&tQ5N!s1&u!uz1uQ5OQ!t9%v!#<@/vQ7u!#<@1uQ7v!t99wp!'Cg6!#<C43!{'dp!#RW$!{0-!zb%Lf:!{0+:!{0+!zj$S7y!{0-y!{0&x!{00z!{0'z!{0,z!{0,{O1S7|!s<$!s1$}p!{'hp+04V!{0/!$+E7OVS7~!{3&4!{3${O1S80!x7080!{3,4!zK&`!zK,_!{3,81!z_,!$+N'p+!0Cv$!sG$2!$;{7!{3'83p!#3c7!{%+!#DD+!{3,84O1S85!{3/85Q80!{3180Q8!$'/7S86!{3$!uo$7!{3$!s1$8!uz18Q5OQ!t9%9!{3/89Q88!{3188Q89!t99:p!'T4:O;S8!#Ab7!#T60!%NV7p!#TJ5O9O3S8<!#B178=!#B1:8!#91$1Q8=!#B1:8?!#B1+8?!#B1X8?!#B1X8?!#B1X8?!#B1X8>!#B1~!#B1M8>!#B1~!#B1S8=!#B1:8@!#B1R8@!#B1R8@!$+Hh!#AFS3ap!#9AB!#y1%Q7kQ7lp+!/6S2!#7u6!/6S64Zp!#~n0!#?z2!#y43!#?z,!#?r?7nQ7oQ!#>t63Z!#>tA8AO1S8B!#6g/B!#>t68!#}Z7S8CQ7tQ!#>d7!t%%D!#6W/D!#>d68!#yi7S8Ep!#>d35a!#>dR3!wZ$!#>d?3Yp+04gQ7|Q7}p!/;v3!#=@6!/;v6!$l83!#=@2!&3e+!#~W%OVS8F!#=@'!#=8?81Q82Q!#<:63Y!#<:BGO1S8H!xQ0H!#<:7H!wN9IQ87Q!#<&8!t%$J!xQ0J!#<&7J!t%9Kp!#<&35`!#<&'L!#<&7!#;G:!%@Z;8!%@Z&8!%@Z;8!%@Z,8!%@ZY8!%@ZY8!%@ZY8!%@ZY8!%@Z~!%@ZN8!%@Z~!%@ZT8!%@Z;8!%@ZS8!%@ZS8P!#VR^!#VD&3!#VD$8Q!s6,RO3S8RO!sK-4Q!%?@,4!sH$!#Va%1Df5p+0!&KZ$!#V@_!#N1/<!~j$Lf<!#N1'<!#N1&8!2TK$8T!#N1+8T!#N1$8S!#N1-8U!#N1%8U!#N1'8U!#N1'8VO1S8W!s<$!s1$!#jG$p!#V@g!#7o-!$SZ7!#=?'6Q5L!tO&Y!#6-0Y!#7t+6!#MF%b!#MF+a!#N-,Z!#VO+!sE'[p+!1ba$!sG$[!#Nn7!#N-'!u9$!w[3!#8h%a!#8r'`!#8r0]O1S8^!#8r/^Q8Y!#8r1YQ8^!#7o8_Q63!uo&`Q5N!s1&a!uz1aQ5OQ!t9%b!#9&/bQ8a!#9&1aQ8b!t99cp!'o$62O;Q1N!tq$_!sd$cQ8WQ!xu$!#MY0S8d!#Dn$!{SC3b!{SD!%+<%!t8+3Wp!#DM-!$zT;!$>X6!#l7-!z/3!%+?3!z/-!z#@8ZQ8[Q!y%73[!y%CeO1S8f!y%0f!y%8f!wn9gQ8`Q!xq9!t%$h!xq0h!xq8h!t%9ip!xq45b!xq/g!sd$i!xq<jO3!0N6+f5!#5g%OQ12Q6QQ12!#5f+0p+0!vl$57!#5p^!#5f/>!#5f%>!#5f'>!#5f'!19Y$8l!#5f,l!#5f%k!#5f/m!#5f&m!#5f+m!#5f+nO1S8o!s<$!s1$pp!$bEIp!#5pD!z]/!$-c7!z]+8Q5L!tO&q!xw1q!ze,8!#4~%d!#4~+c!#5f,r!s:&!#6,,]p+!1+[$!sG$s!#6N7!#5f'tp!w[6!{Y&c!{c+b!{c1uO1S8v!{c0vQ8q!{c2qQ8!#ch88wQ63!uo&xQ5N!s1&y!uz1y!{s$!t9$z!{s0zQ8y!{s2yQ8z!t99{p!'v164!{s&qQ8w!sd${Q8oQ!xu$!#\K-!#SS&!{PC3d!{PD!$S+%!t5+3Yp!$$?%!%1C;!/bi6!$$C3!z+3!$S/3!z+-!y|@8rQ8sQ!x~73]!x~C|O1S8}!x~0}!x~8}!wk9~Q8xQ!xn9|O1S90!xn/90!xn790!t%89!xd$!xn15d!xn/~!sd$1!xn<!%]W$3RS92g01DcS9!#DK$1!vu&!$vX$CQ12f=f8i3U4f_ini3V5f!%yz$W6f!%zJ%X6f!%zI%Y5f_leni3Z6f_!&$B$[4f_opi3\6f_fromi3]4f_obn0112[!#Fu&U13V13W13X13Y13Z13[13\13]Q5v!tT+5!sZJS94!#6V$95O2S96!wF096!y4,7!#3J%c!#3J+b!#42+97!#3^+!sE'\p+!1:i$!sG$8!#ro7!#42&99p!#8b33\!z$-!#<y+!z2,9:O1S9;!z2/9;Q96!z2196Q9;!y/9<!vM$@f!#`g&!vMG=!w%+7!sZL!$U-09>Q5OQ!u3%?!{<0?Q9!$U-19>Q9?!u39@p!&zX35cf3O;S9AQ1?!zY+!xB@97Q98Q!wD74k!wDCBO1S9C!wD0C!wD8C!u79DQ9=Q!v:9!t%$!$XB/9E!v:8!$XB7S9Fp!+346!v:$Gg035TS9HQ9!%GM$3S9IQ!0tC%3Q1N!u%$<!t+$@Q5}!x]+6!}<LA!#@%%94Q5{Q95!#?|'S9J!{T%KQ9Jp!#n~0O9S9L!tM'D!tM$FQ!sO;MO3S9N!4=>+6Qp!#B^bp+04j!t?+!#A:ep+04Y!#:9-!$|`7OVS9OQ9MO2S9PQ9O!uDE3c!uDD3!tU$!uD,3!#KA0!uD7!/x=6!$8R3!uD3!%},+!$h[%OVS9QO3S9R!&ZU%1!}=/!{X+!z^7!}r%O2Q9IeS9SQ93Q9NQ9R!sm$3!v@&TQ!#9p%!3zM~!3zM~12!xL'O!x?$!,pc$5!,{v$5!-/v$5!-;f$5!-TG$5!-aB$4!-nq$4!-|X$4!/2a$4!,+h$4jO4Q9KO4Q9!,'L$4!,+O$4!,+O$4\O!'?z+!s7$!,0d$4UO4S9UQ9UO!1:u'mQ9P!4'l$9!1i#+!#Ca$3O3S9!18e%S9X!sX$!3AI,9OO1S9Y!sc&Z!s?'sQ6QO!4+g%9[!'1b,!#jr$hO3S9\!s{'!2#^'mQ1v!s_/^!s],Xp+04gO3S9_!s]'`!s]-y!s]/a!s],H!un%3S9!1cd%S9c!s]-{!s]/d!s],!}j$fO3S9e!s]'f!s]-~!s]/g!s]+!|j%cO3S9h!s]'i!s],22!s]/j!s],!}D$bO3S9!2z&%S9l!s]-5!s]/!1Sh+p!$Hj&aO3S9n!s>0Qp+04`O3S9o!s>0Pp+04_O3S9p!s;,Op+04^O3S9qO2O2O2S9r!tV'!1H=53!2U{-4!2U{$9t!sN6!1]A-4!1]A$9u!sN6!1];-4Y!sN%v!sN6!1]>-4k!sN%w!sN,6QQ2<O3S9x!}$$!'sm-4!%EH$9y!sy'!'sm&!1]c14!1]c6S9z!v+'{!t<1DO3S9|!sw$!0YM14!1Wq63!1]w04!1]w;S9!30a%S9~!xv-L!xv-:0!u[5^!tB7!1^I04!1^I5S:!3?d%S:!0H$74n!s~7!1^L04m!s~7!1$'$O!#3&$:4!vX-PO3S:5Q9!2RG%S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:F!#:#%kQ9UO2Q93Q9XQ:!+Vl$mQ4VQ5Jg00=DS:Gg00=bS:Hp+054g0377S:I!#64$2O1S:JQ:GQ!sE%6Q2!tJ$KO1S:LO2Q5JQ:L!sF+2\Q9!'0]%S:M!&qg%p+02R!sf&5Q!t$+S:NQ1m!s%$!ta,Q:Gf0O1!t?,9!&s9$1S:O!t<&O!t<,_!#Dq/!#C6$@!#HmL:PQ5O!#G8%:!#Kl%f!#Kl+e!'3?2!#Y|,_p+!26K$!%[z$p!#ZB3!'3?+!#@@3!#G{%e!#H,'d!#H,-O1S:Q!#G#-:QQ:P!#G#0:PQ:Q!#G#6O2S:RO1S:S!zp%!4J='Q4V!vr,:!vr+T!vp$T!vp,`!u@$O2S:UO1S:V!sm+i3^1XpB113^f0!sn&8!x{&W!x63!x3&!x=-V!t^1!|O$h!#>M$3S:!2+y%S:Y!xz2Q1o!x{$f!uR&Z!sz&1!y9-2a!xt6B!xtN[!xt,<!x:&h!x:,g!xt3!y8-a!y=$!xt0!yV1!xt-!#H^2!xj&g!xt+f!xt3\!xt0\Q:[!xt2[Q:\!xt9!vL%]!xq6f2!w_+2!vc/b!u3$!y+%^!ws+S:_!xb%i3_2CK!s2$_!#gC%!yj'!wi$!wt0!}T'!|2&S:`O1S:a!xq6gp+056O3S:!#@'&:c!zH'!xD6A!xDNd!xD,;!wb&g!wb,f!xD3e!#WD,p!{j%!xD-!sD-d!xD0!~?3!x:-!~D,!xD0e!xD0eQ:d!xD2dQ:e!~:;f!#607!w>+1o!sM%g!|L20!s=%h!xD+i!x0Ic!vT$!y'%j!y'-k!~g1!{n+S:l!~i5!sz&!tK,m!xn,kp+05:O3S:n!xn'o!sb-gQ:g!s]+p!u&Bf!w[$!sU+q!tr%S:r!zt=!t+-s!tc,jp+059O3S:t!tc'!2rT$mg018HS:v!sZ&wf0pB0!t3$xQ:pQ:s!tB%eS:y!s?$_!w,Dv!w`%z!tV+{Q!tD,|Q!s~&{!s~+}!s~%!{l$:01!y2%f2O1pB212:Q!wG+!vf3!t0,~Q!v:+;0!v:+:u!t;$~!u;-;1!u;&!tW&~!tW-;2!tWA!s>&!z{&!s:%!v16:v!v1+!s1$!#3'-!~q+;3Q!{_5:z!s^0!{J';4!u^';5!t8A!{6-;6!{6,!{#7!sW$!t$-7Q!zm+;8!ta=Q!}E&;!4'g&S;:!tbA!{&2;;!wn'<!{&8!tf%!t+,=!yR,;>Q:wQ4X!z^&;?Q;:Q;=!x,+@!wSG!z^+;A!t2+B!t2-CQ!s~&B!s~+D!z^K!vW2!t0-EQ!un,F!un+;!,B@$mQ1o!sN&G!uU-HQ;E!uU/I!uU&;CQ!sB&!tq,J!zx[!sX1p+02T!uN,!#A:&!#@Q4!xI'!#7i$;KQ!#=-+!#<L&!}<,c!{Q6;9!#6<,;LQ!#6}-!~M7;9!#5/,;M!~M-N!~M2;M!~M/O!~M0;M!~M/P!#3~V;9!#3~,;Q!tW-R!tW3Q!tW/S!tW1Q!tW/T!#3~[!#3M7;A!~7/UQ!~i7!zi/;A!}#/V!zi-W!zi/;HQ;V!zO/X!zO1V!zO/Y!|BW;A!|B/Z!tW-[!tW3Z!tW/\!tW1Z!tW/]!|$v!sA2!uH%!|03N!#?[,57!#Jt$;^O1S;_!#O[$;_!sF+!%6V$1!#DG0>!#DGL;`Q!$#93;`!#Bb0!sJ&!#Bb7;a!s,%b!}{'!#6A/WO1S;c!u%$c!u%,^p+02bO2S;dO1S;e!#81,f!w}'geQ;gef0O1O!#<f$^!t$,!s%%:!$R5$GQ2HQ4d!'R?%;h!s;$!+Ny4HQ!+Nm$O1S;iO1S;jO1S;kO1S;l!s<%m!vz$g037US;n!t&,!s+%;i!sd'o!s,%pQ;hO2Q;nQ!tB,HQ;k!sM'!#^y&;rQ5J!v-&!u2/!s\+!sw'sO2!s>&;hO2S;t!s6+!sN%!+P8%;uO2S;v!sC+4fO2S;wO2O1S;xQ:JO2Q:!'xl$!#Vq'Q!#f-&eQ9XeQ93Q9]Q:Eg0382S;yQ9Y!#ew'9_Q:wQ4hQ1mQ:v!|x%!+P{&Q4k!{[-000pB012;Q4nQ1of0O6S;z!sM$!40V%p!$Wx&iO3S;{f0O2!{X$S!s^$TS;|!xB3!s%2!uu/!'dp'4_O1S;}!v'%~!s,$<0!vJ0GQ!s>'!#>|$!s@/!+T2%`!sF%2!s,%3!sM4!+To%<4O2S<5!wP22GQ4aO1S<6!sK%7O2S<8!sh2!sC'9O2S<:!sh2!tG';O2S<<O2S<=!~[$!tw2HQ!ze$<!'gL%S<?O2S<@!|X%Q5}p+054!z;,2HQ!'gl$!sS%AO!'P/%1S<!1;@$!vq5<>O1S<C!sW%D!u93!s>&E!{/$<F!yd+!#ko%e!x,,!yX,!sK4O4!z/$`Q:DQ:wQ!y9+9\!y#4<G!sx,<:Q<<!~v'<HQ!#lU&eQ9`!{%%cQ:C!sx0!z3+Ip+04XO3S<I!t25J!z30<8Q!wd$!t:-KQ!#m2&eQ9c!t:%fQ:B!u41_!t$5L!u4-5!s}%!sx%MQ!#mM&eQ9f!sx%iQ:AQ9g!'QK$p+04cO2S<NpB0000!sH$lQ:@Q9j!sH,bO2S<O!sH-sQ:?!ux1!#lI,S!sY%3Q1VQ!#l|$9oQ9p!#4E$!u35P!#7`,!|>4;}O1S<Q!yp'R!{w5!sC,!#_R+S<TQ!#mP&eQ9s!uo%tQ:>p+021!s4$uQ:=p+01m!s4$vQ:<!+Rv$93Q9wQ:;p+01!s^%{Q:!#;q$2Q;hQ<RO3S<U!wQ$zQ!+^p$;!-;6%!#4^+!+^f&!+^n'Q!+^M+!+^i%!+^K&00S<V!sH$!sE:!+_,AQ4nQ<R!+^}%Q4!'Xz$SS<W!&k|%TQ<UQ!#mP&eQ9{!uL%~Q:9!uL-SO3S<X!uL$}!uLDk!t}50!+a/+<Y!+a/B<Z!u'$S!u'5[!u',XQ!#n;&eQ9~!u'$:2Q:8!z612Q!#pZ4!3FV04]!#m$4!zD3!zA&!#;p';tQ;vO2Q!#:}$!yj&\Q!#n^&eQ:2!t_%3Q:7p+01U!s4$4Q:6fK!vt,4fO3S<]!vt$q!vtDl!xsb!+dr'!vn-^!vn,]!#oK'eQ:6eO4!s$E!~5'!$${~!$${~12Q15Q9QO1g039US<_!s3$O4g03;3S<`!s5,<QS<a!s5,>3S<b!s5,?RS<c!s5,A0S<d!s5,BOS<e!s5,CmS<f!s5,ELS<g!s5,FkS<h!s5,HJS<i!s5,IiS<j!s5,KMS<k!s5,LkS<l!s5&Q5!s]'Q5!sX-NIS<m!s5,OgS<n!s5,QES<o!s5,RcS<p!sl'1!xQ~!xQ~!xQ%OO1S<qQ<_!s1$O4Q<`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0$S<rO4Q<n!s=+o!s0+p!s0&!#<,%!#<E%g03TES<s!$6[+!$L4e!$;a'>!$;aU!s`'!$E}K<tQ5{Q5vQ<tQ5xO2!$<B+<uO1O2S<vQ<up!$Mk~!$Mk3S<wO1Q!vuG!$XUM!u>'!$W1~!$W11S<xO1!1;E+VQ1qQ!$4p-<q!#:c%O2!yf+UdS<yQ!uw%yQ!sg4!sa%v!sa,!s_+WDS<z!s_&z!s_;y!s_6XdS<{!s_&{!s_;{!s_6ZAS<|!s_&|!s_;~!s_3Q5k!sZ%5k!sZ:22!sZ5l!sZ&l!sZ;5!sZ/!}U,[`S<}!tr&}!sb&!sF/]?S<~!sF&~!sF6^]S=0!sF%=0!sF+!sC&`<S=1!sC&1!sC$S=2O3S=3!#G{$!ts1!$3b%g03aZS=4!#8-$!s;&Q=4!#3g$!2Op4g03c8S=5!sV25!sV>dVS=6!sV26!sV>f5S=7!sV$S=8!sY,7!#5k$=!4jN1<qQ2<O3Q1!$1}-Q=1!}d,9!}id!#5[+?!#5[[?!#5[L=:!#5[%=:!#5[1=;O1O2S=<Q=;p+!&FrMp!#3H?!#3C-!%k87OVS=!&d4%!ws'B!y>&!w,+:!w2:3f!w2D!%`?%!w,,@!w,\@!w,N>!w,'>!w,3?!w,%@Q=?p!$oD%3Zp!%/H'p+!&tZ7!%\Y6!$oH-!w,/!%4r'!%ay-OVS=AO1!$=;,!w$H!{4MQ!uI'!%q`=p!yUO!uI3!yU4OVS=B!uI&!$?N0!#4=2<qQ2D!~#%!$?E/Q=1Q=B!z;B;!v>:!$-2$!v>@!%5/%!z;,A!z;\A!z;NC!z;'C!z;3D!z;%EQ=Dp!$RC%!z@,!wu7!1K^6!$vb3!wp/!$ve'!%6i-OVO1!$C7+!v|H!z<MQ!uE'!%xvBp!z<J!uE3!z<4!uE'!$EG6!#=E3L!#=E-!#9?/<mQ!#5P86Q=AO1!#VB+!s8$B!s8%!#VE0!t<-!t%1h!#=X$!t%47!#:ZD3ep!~LC!%jJ%Q!#8{&!#4o+!'`Z;!1R56!%==3!#8{2!%jM3OVS=F!v917!vc$!1_58!$GO'<qQ2PO3Q=!sI&!#@D$!s$AeQ9Re!#W'-1g03gUS=GQ1>Q9QQ9AQ9LO3S=HO1S=IQ1?Q!sB&OQ9GQ9MO3S=JO1Q9HQ=I!#?y03g03hoS=KQ=HO1Q=KQ=JO1S=LO!674%g03jIS=M!s>&NQ=LO2Q=NQ=M!sY$!+qS$eQ1:Q=JQ=H!s2&!+Ye$!$`[k!$|@-=Q5;Q5Lf=O!$|@&!s0$xO2S=!4xB$=P!#4a&wQ=PO1Q5{Q=O!$|@-=Q!$|@%=QO!$|@&=QO!$|@&=RO1S=S!s<$!s1$Tp!$b#~!$b#3!$qC+L!tO&U!#yZ/=UQ!$h}3=!3e/$!$h}'!sJ&!$gz5=VQ63!s~&WQ5N!s1&X!t11XQ!$i,3=XO!#z4/!sJ&!t17!|D$1p!$i,5=ZQ1NQ=UQ=VQ=XQ=YQ=SQ!w#$!$gA1=[O3!y^H!$duM!t9'!$du~!$du1!x:+!x26!$rO2!x27!$rO8=\Q=WQ!wz6!$q=2!wz7!$q=8=]p!$q=:=^!wz'\!wz$]!wz<_O3O2S=`eQ=`ef6f0!+Bt%Tf0O!5e[%f5!%?,%!%0Q$RQ9!$T{$IQ1VQ!$ly/Rp!$ly~!$ly~VS=a!$i_$=bQ=a!uDE!$ly~!$lye=cO3S=dO2Q!$l>'=dQ!$l3~!$l3~!$l30!w^%!$l3~!$l3M=eQ=e!#=5+mQ=b!#q'$=f!$+q'S=!3N'$!$ky,=aO1S=h!sQ&!$L{&1sQ6!5b,&S=jO2!#~Q'S=k!t1,1v!sM/l!#}~'S=m!sK-y!sK/n!#}7'S=o!sK-{!sK/p!#|b'S=q!sK-~!sK/rQ!$jw'=s!#F,,2!sK/tQ!$je'=u!sK-5!sK/v!#{0'S=wQ1VQ!$i8$!$hn$!$hL$!$h&/R!$h&$=x!#xb'S=y!sF1DO3S=z!#v}'S={!tK-L!tK/|!#ui'S=}Q1VQ!$dX'!wa%~!s|-PO3S>0!$dX+>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>=O2S>>O2S>?O2S>@O2S>A!$dX'=e!$dX$=gQ>!-RC$!$#E$LQ!$cS1;^!wa$!$^1?!$L95!sU01!sU+!$]d&fO!$Is+!sQ0!$ZR4lO1S>B!sT+!$9;$!$>7'!sb-Q!$Q+2!$9t,!w'%p!#Z/&5O3S>!3T^%Q:R!uX&:m!su@!$[s,p!$Ap'U!sb,!$JL'>DQ:s!$D1+>E!t|+!$T&-ip+058O3S>F!s^'GQ:x!sa$!$DO'>H!$?]$Q:{Q!sN,I!sN'!$D['>!$Ia00!$B84!tw'>DQ:{!tk-!$^$+!tM&{!tM/L!tM&!tA&{!tA/M!tAA!s>1!$Az-!w+0!$NI2!w{/!wi5;7!sc@!wi@;7!wi-NQ;=!$Dx+>O!u|+;=!w/-PQ;H!sO$!$E+'>Q!u:&;B!sN-R!sN'!$E8'>S!wWLNQ;B!tY-T!wW,!tM%B!tM/U!wW'R!sB'!tA,V!wW[!s@&!$FS,SO!$F?3;_Q!$D8+!$CS'>WeQ>W!$CSH!$Bl%>XQ!$Bo%Q;nQ;pQ>X!$BK$>XQ!$B9'>Y!$B98>XQ!$B+&>X!$B+$>Z!s6,uO2S>[!s6+4fO2S>\O2O1S>]!$AwC=geQ93Q=kQ>@Q;yQ=h!#;p'9_Q!$@aF>XQ!$@?&>XQ!$@2+>XQ!$?p+>XQ<4O2S>^!s6,7O2S>_!s6,9O2S>`!s6,;O2S>aO2S>b!$?4%>XQ<?O2S>cQ!$>A/>XQ!$>+&>XQ!$=w%>dO!$=w<!u],O!$=w8=mQ>?Q!$=X->`Q>a!sT&S>e!$=X,=m!vb%oQ>>Q!$=#1>_Q!uJ$!sa-f!$=#,=o!sa%qQ>=Q!$<`->^!s^%!sY%g!$<`,=q!sY%sQ><Q=rQ!$<S-=uQ>;Q=tQ!$<F-=wQ>:Q!$;X1>XQ!$;>&>XQ!$;+->h!$;+,=w!$;+&>9!$;+->8!$;+->7!$;+->6!$;+'=yQ>!,tG&!t@%3S>i!$;+/>!#EX$!$4h4<Y!$4h>S>j!$:`X>k!$4k'>i!$:`,=y!u$%{Q>4!u$-SO3S>l!$:`/>XQ!$9a;>m!t+,l!$9a,=!$;f$=}Q>3Q;Gfbp!$8p7>ZQ!~%$!}v%!wV&n!$8p,=}!$8p&>2!$8p'=~Q>1!$8p'!~b%3S>o!$8p/!w-<!vg$!$8pq>p!u},o!$8p,>1!$8p~!$8p~!$8pU=cO1Q<_!s-$O4Q<`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0+n!s0+o!s0+p!s0'1!wO~!wO~!wO%aO1S>q!wR$a!uN%`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0$S>!$7n%!s='o!s0+p!s0&!#Rs$=f!~Q&!$3r%Rp!$7ih!$62~!$62:>s!$62+!u>@!$62~!$62e>t!$623!#W%->!$622Q<yQ!ur%yQ!sb4!s\%v!s\,!sZ'z!sZ&z!sZ;y!sZ5{!sZ&{!sZ;{!sZ5|!sZ&|!sZ;~!sZ45k!sZ%5k!sZ:22!sZ5l!sZ&l!sZ;5!sZ/!#W<&<}!tm&}!s]&!sA-~!sA&~!sA4=0!sA%=0!sA+!s>%1!s>&1!s>$S>uO3S>v!#Hk$!t_1!$5M,=c!$4U-4!}V%!$4U4Q=5!sQ25!sQ=6!sQ26!sQ=7!sQ$S>w!$5N-!#3K$x!sW1>!$5N>!}$$!$5Ne!$3o~!$3o:>y!$+Z<!uN$!$3oe!$28~!$28:>z!$287!uI@!$28~!$28e>{!$28G>!$28=>{!x\B!$28e!$0Y~!$0YM!uE@!$0Y~!$0Y~!$0Y5>!$0Y<!~:96Q>z!$0Y2>{!$0YQ>t!$0Y<!#5e?!$0Y~!$0Ye>|!$0Y2>y!$0Y:!#kP'>!$0Y%>v!sI%O2!s$EeQ=d!$0Y0!$08%=c!$0T'>}O1S>~!$0T+=a!$0T'?0!$0T$>~!$0T1Q=KQ>}!$0O$?0O1S?1O!7@]&=M!s9&2Q?1O2Q?2Q=M!sT$!$0J,?0Q>}!$0J0!#|+j!#~%&!$-~~!$-~2=ZQ!$+,-!#|%j!$+,~!$+,:=^Q!$%L%?3eQ?3!$%L3n2!$l`%10211000!s'$pB013T!sL$Zf0O1Q6SQ1qQ7eQ7f!xS&7~Q8!%}O$0Q86Q88Q8:!&Pg'!'5t-!&'?&8FQ8L!sW'I!sW$K!sW<O2f0Q8Q!&4X=!ym`p!&:k/!ymfp!&AtR!&=U%`!&=X$p!/2&:O;Q!&=\,!uo@!&=\~!&=\p!&;w'!&:}8!uo+j!&'x,?4Q!&'s15!$IM+;!&QF%!$J/F!&&y&;!$J%L?!%y0$S?6O2S?7!$4d/?7Q!&\C3?!3lz$!$5_'!sJ&!$4d5?8!t\$@f;!&%0L?9!u8+!%6dK?:!u'1:Q!&]E3?:!u'+!s9$!sJ&!u'7;!zh55ap+02kO;S?<!&%'+5Q!vL5!&w_3!vL6!&w_9?=Q?9Q!uB5!&wG3!uB6!&wG9?>!}+7!uB+?Q9HQ?<!#;v$S?!5S2'3Q1NQ?7Q?8Q?:Q?;!$QR+;!$QRU?5Q5{Q?!,Jv+S?AO1O2S?BQ?Ap!'EH0O9S?C!tM'=!tM$>Q!sO;DO3S?E!&$-2!#64_p+04h!t?+!#64ep+!'$DHS?FQ?DO2S?GQ?F!uDE!&ifM!uD'!&if~!&if1S?HO3S?I!&$-15!xE'!{N$!z\7!|x+O2Q?@eS?JQ93Q?EQ?I!&$1%!vC%KQ!&$1~!&$1~!&$12!$:n72!$:u-!$:n?k!$:u'!x[$O4Q?BO4Q?!08f$4!0,L$4!0,L$4Z!$:|2!01a$4SO4S?LQ?L!#G]+mQ?G!#s7$?!0$K,b!td%3S?N!#IP$S?O!sX$!$;6,?FO1S?!&$n%?QQ9[O2!$9d+?RQ1VQ!&#Q-Vp+04eO3S?!5DF%S?T!sJ$!&#>,F!t{%3S?!6-{%S?V!sJ$!&#',!|g$dO3S?!$<z&?X!sJ$!%~p,!{T$aO3S?Y!sJ'Z!sJ$!%~],!{s$`O3S?[!sJ'\!sJ$m!s+$p!s+$!$;z'2!|?'4]O3S?]!s;,Mp+04\O3S?^!#LP$S?!$=S&?`Q!$;>'1!#_f+!|q$!%|d-!5b{$?a!sN6!5kK-4!5kK$?b!sN6Z!sN/i!sN%c!tL$!%}N5]!tu%!5l//!uA$!%}N1\!%}N6?!xQ+f!t-$!%}@8!%{|7N!%}@0]!%}@;?!5<a%S?hQ1VQ!%},6!4h}63!5cg04Z!%|,5?!,js%S?jQ1!%},5!3v~63\!s~1k!s~7!6>+$O!{~&lQ:5Q?!5f/%S?mO2S?nO2S?oO2S?pO2S?qO2S?rO2S?sO2S?tO2S?uO2S?vO2S?wO2S?xO2S?yO2S?zO2S?{O2S?|O2S?}!$?E'?L!$?E$?OQ?!6<3$mQ!%Rc+Hp+052Q!%|h-?~!s@,4!%FY&@0!$3,$@0!sC+2ZQ?>!$ZJ%@!$-n&p+02P!sc&3!%|e,@2!~t$!%|e7;_O2!$5#5f0Q:K!s\3!$A$3!$:C6S@!$@X-!%we/SO2S@!%Yr&!s}0!$@}1!%y2+S@5!t_%!$8\'!s]-Q!%o,;]p!&Wz&S@6!tr,!~u+e!#8<$3S@!6|i%S@8!%Th&!%Vk5?!#G,L@9!%t4+9!%sR7!%t40!&M:,^p!%V2$O!%t4+!&MX0!%t4,!#fy3!&#>+!&T'+!#9\&;O1S@:!#F?-@:Q@9!#F?0@9Q@:O!%XP8@;!xy&!%sMA!$Ev,S@<!y`,`!se'm!$>k+@=Q!%q_,:sQ!%~R'@>Q!%p\':{!s>-?Q!%otD!t9'@=Q!%oR,@>Q!%oB'@?Q!%o2y!z%/!yo,@Q!v]+!%n`A!v]0A!v]5;7!v]-BQ!%m:,;=!vE-CQ!%l[';B!s>-DQ!%ksD!v]+BQ!%kQ,@CQ!%k#'@DQ!%jonR!tJ,!#3v&!#3G-;KQ!#38+!~j4@8!vz-LQ!z17@=Q!%i{,@>Q!%ik'@?Q!%i[D!sm/R!sm0S!sm-!%hq\!y40UQ!xd7@BQ!%h9,@CQ!%h%'@DQ!%gqD!sm/[!sm0\!sm-]!x@v!sA2B2!%g/5@!&,i-55!%g/$@EO1S@F!#;;%F!#7}+[!#7B5<!#7BMGQ!&v&3@!+kt1!sJ&!&01;@H!#:^4L!uC$!&:r-p!&]e&S@I!~2-J!xL%S@KeQ@K!$JL<!%e#';xQ?~O2Q@!'3#$!#>$'Q!#Iq&eQ?OeQ93Q?RQ?|Q;yQ?P!%co'?S!$Dm/4VQ!%_j$!%_E12Q!%_--@!$J6$!%^I,!$E<'!sp+!t2,!sK4!$GP$?TQ?{!%\;0e!%Z-3@MQ<HQ!#K7&eQ?T!u@%VQ?z!%^38Gp+04VO3S@N!st5OQ<KQ!#Ka&eQ?V!st%XQ?y!st0?S!sb5PQ<MQ!#Ky&eQ?!%gh$?ZQ?x!%]W/aO2S@Q!$Gm+?\Q?w!%]W/`O2S@R!sH-`Q?v!%]W2!&K$$!#L4'?!5:1%!tf5SQ<TQ!#Kx&eQ?!%aM%vQ?up+01o!t0$aQ?tp+01k!s4$bQ?sp+01g!s4$cQ?rp+01c!s4$fQ?qQ!%\@$?eQ!%ZV0!#JX&eQ?!%`M$?hQ?pQ!%ZH$?gQ!%Y#0!#Iz&eQ?h!sT%jQ?o!%Y#2!#L34L!#Hz0[!%Y#E<\Q!#J5&eQ?j!t<%kQ?np+01S!s4$lQ?mfIQ!%XN$?^Q!%W30!#I_&eQ?m!$EA~!$EA~!$EAU?H!$EA$?H!$>f$`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0+n!s0+o!s0+p!s0'1!wO~!wO~!wO%FO1S@T!wR$F!uN%`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0+n!s0+o!s0+p!s0&!#]5$!#]#&!%R2/!#s>e!#i\'<!%<0[<!#q,L@U!%<0%@U!%<01@V!#>,$WQ@Vp!#tu~!#tu3S@X!%V%1!#y~e!u>'!#y~~!#y~1S@Y!$Fu3?!'AB$mQ1sQ@T!$Fu5!ur%yQ!sb4!s\%v!s\,!sZ'z!sZ&z!sZ;y!sZ5{!sZ&{!sZ;{!sZ5|!sZ&|!sZ;~!sZ45k!sZ%5k!sZ:22!sZ5l!sZ&l!sZ;5!sZ/!#bI&<}!tm&}!s]&!sA-~!sA&~!sA4=0!sA%=0!sA+!s>%1!s>&1!s>&S@Z!#@1$!t\1!$Fb,?HO!$Fr/?FO!$Fr:!sQ15!sQ=6!sQ26!sQ=7!sQ27!sQ6@T!$Fl9!%VE%!$>~3<w!$BL3<x!$@<G@T!$@<:2!t77=F!$>&2==!$;uO!y$-!$:r0r!t=56!uN$!$;p0<x!$;pQ!y,$!t%48!s|/!4a;9?l!vB-PO3Q@Z!sI%O2!s$EeQ?I!$9V7?HQ?<Q?CO3S@[O1S@\!$9V+?FQ??Q?DO3S@]!$9V$@\O!$9V4@[!$9V$@]O1S@^O!$9V,!s9%_Q@^O2Q@_!s9$[!$9V/@]Q@[!%Bz5!#{Oe!'cq&!#{O~!#{O1!'cq-7s!'b4%!'xx8p!$$W%@`Q1N!sV'uQ7w!u-+!#~p1@aO3!vAH!'g4~!'g4p!'eO'!'dU8!vA+b!vA&8C!sS%!vA<cO3O2S@deQ@def4!%=|18R!%=r+!$3{$!$+e$!$&e/Rp!$&e~!$&e~VS@e!$#H$@fQ@e!uDE!$&e~!$&ee@gO3S@hO2Q!$&#'@hQ!$%t~!$%t~!$%t0!w^%!$%t~!$%tM@iQ@i!#7{+mQ@f!#__%j!#^o'S@!%=/$!$%b,@eO1S@l!sQ&mQ!%=_$!#|7&@nQ1VQ=l!#]?'S@o!s8$n!#\['S@p!s8$p!#\1'S@q!s8$rQ!$$r'@r!s8$tQ!$$`'@s!s8$v!#[#'S@!%<?$v!~'$a!s+$b!s+$c!sP$x!#ZC'S@u!s8$z!#Z#'S@!s\$=|!#X{'S@w!sb$!#{A&!u]%xQ>0!#{A+@yO2S@zO2S@{O2S@|O2S@}O2S@~O2SA0O2SA1O2SA2O2SA3O2SA4O2SA5O2SA6O2SA7O2SA8O2SA9O2SA:!#{A'@i!#{A$@kQA!#fu,@0Q!#zN1@E!wN$!#y^>!#pg6!sU0!%;`3@!-SA%!#H%+!#ya9!%<b+!#mr1!sZ-Q!#u>2!#fS,!%/]'Q;a!u>&!%;FBV!tA2f0Q;d!sb,!#qg'A;Q!%;:0!&cf'A<Q!%:p-!s>,=Q!%:`C!t9+A;Q!%:T,A<Q!%:D'A=Q!%:4y!vWA!%:4B!vW?;7!vW->Q!%:$0!v?,?Q!%9p-!s>,@Q!%9`C!vW,>Q!%9T,A?Q!%9D'A@Q!%94nQO!#pD3@FQ!#n@+!#mf'AAeQAA!#mf<!%8T'>]!#mfC@ke!}m$nQA9Q;yQ@l!%7c'!#mf4!%6D$>cQ!#mL%!%5v,!#mL4!sp,O!#mL8@oQA8Q@MQ>e!#m,,@!%4}$@pQA7Q@OQ>f!#lT,@p!sC%qQA6Q@PQ>g!#l5,@!%5+$@rQA5Q=rQ!#l$-@sQA4Q=tQ!#ks-@tQA3Q@SQ>h!#k<,@t!#k<&A2!#k<-A1!#k<-A0!#k<-@~!#k<'@uQ@}Q!%4P$?eQ!%320!#k<+@u!t{%vQ@|Q!%2|$?gQ!%2Z0!#k<+@v!sT%wQ@{Q;Gf`!sK'n!#jK,@w!#jK&@z!#jK'@xQ@yfIQ!%2%$?^Q!%0f0!#jK+@y!#jK~!#jK~!#jKU@g!#jK$@g!#cs$`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0+n!s0+o!s0+p!s0'1!wO~!wO~!wO%eO1SAB!wR$e!uN%`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0+n!s0+o!s0+p!s0&!#Ed$@!5=}&!%-K-!#jKe!#hl~!#hl:AC!%0c1!#hl~!#hl}AD!#hl3@!#C?&1sQAB!#hl5!ur%yQ!sb4!s\%v!s\,!sZ'z!sZ&z!sZ;y!sZ5{!sZ&{!sZ;{!sZ5|!sZ&|!sZ;~!sZ45k!sZ%5k!sZ:22!sZ5l!sZ&l!sZ;5!sZ/!#d=&<}!tm&}!s]&!sA-~!sA&~!sA4=0!sA%=0!sA+!s>%1!s>&1!s>&SAE!#aU$!t\1!#h\,@g!#hl0!}S$!#hl8!sQ15!sQ=6!sQ26!sQ=7!sQ27!sQ6AB!#hl9!%1^%!#g[3>s!#hl3>t!#hlGAB!#hl9>u!t78|!#hl2>y!#hlO!y$-!uS0>!#hl7>s!$}^3t!#hlQ!y,$!t%3>w!s|->x!#hl8@x!vB-PO3QAE!sI%O!#hjCO2eQ@h!#hl7@g!#hl'AFO1SAG!#hl+@e!#hl'AH!#hl$AG!#hl5AF!#hl$AHO1SAIO!#hl,!s9%JQAIO2QAJ!s9$F!#hl/AHQAF!${D5!#hl~!#hl}@`Q!#gl-!#aSj!#gl~!#gl:@bQ!#fl%AKeQAK!#fl3!${D>!+Gw&!sA$12701!s^$8!sD$Rf1f0O2!+wq'1!+wq$7!sF&26f0O1Q4kQ!$tc02m!$&$+3!$tcU3!$&\LAL!$tc$AMO2SAN!$B{/AN!,L[+m!$R+%Y!$R++X!'x^+AO!s:&W!sE,Rp+!6N4$!sG$P!sf&!sG-V!'x^+AQp!zw43R!$Re%X!$Ro'W!'t@/ARO1SAS!$s--ASQANO2!$s--ANQASO!$r36AT!$vT%3!$vTLAU!w%+!$F1KAV!vt1VQ5OQ!u3%W!$FH-AWQAV!u3+!s9%VQAW!u39Xp!,in3!/OW$cO;SAY!$v\'2mQ!xE@AOQAPQ!wG74a!wGCZO1SA[!wG0[!wG8[!u:9\QAUQ!v=9!t%$]!v=0]!v=8]!t%9^!v=5!-6^%O;SA_Q9HQA!#|-$3SA!'jp'3Q1N!u#$T!t&$X!$4y+3!$4yUALQ5{QAM!$4@+Aa!{U%bQAap!-Pk2SAc!tM'\!tM$^Q!sO;dO3SAe!96w1!#8p=p!%50I!t?+!#8pBp!#IL:p!,Ax0!#6}-Mp!/K?5OVSAfQAdO2SAgQAf!uDE!%Hp;!#3A-p!uD0!#8s6!uD2!4qD6!+\I-p+03@!uD3!0#++!4qG%OVSAhO3SAi!$wW0!};%!{V+!z\7!}s+O2QA!$JB$AeQAi!$wT%Ad!#l9$1!#[,~!#[,~!#[,%!xI%!#t&=!1}_$4!2,q$4!1}_$4!1}_$!&3%1!#tC%`O4QAbO4QA!#tM+p+04!1}[$4R!#t[2!1}^$4KO4SAjQAj!#Cj+mQAgQ1oO3SAkQ;{!#EK$SA!'tB$!#t[,AfO1SAm!sQ&n!88e$!&-h'A!&2J$wQ?!6xx%SAp!s8$!8bD%p!,bO&MO3SA!s\+r!sJ$|!#rv+A!7oW$!0'W,!zp$Y!#GW&SA!7Cj$3!sG,!{4$X!sG,u!sG$6Q1VQ9bQ1VQ@NQ1VQ?U!tX,Ep+04TO3SA!%X`%SAw!se'xQ!#M[0!{t$!$u]-Q!#6=$y!sN6!8/d-4!8/d$Az!sN6!89,-4!89,$A!80\53R!sN/a!sN%!89U:4!7/e63E!$vz1T!$vz6A!&4t&A~!sz$!5Oc74V!t-7F!$vz0U!$vz;B!s5&SB!73T$!5AQ44!72x63!80,04!80,5SB!#T,%SB!{;%!s~3!6<@63T!s~1c!s~74!so$O!{a%B5Q2QQA!%Jr%SB6O2SB7O2SB8O2SB9O2SB:O2SB;O2SB<O2SB=O2SB>O2SB?O2SB@O2SBAO2SBBO2SBCO2SBDO2SBEO2SB!'ts+Aj!#5L$AlQB!'ts,!$`3&4l!$^0&BGQ5JQBG!$`N+RQA!,2<&B!#qd&p+02H!sa&m!$c-$BI!~3$!&7z?!sy'Up+!6[T$!#zu1!vd$]!t^$!#Z++!su-!&8B4!su$V!$d857!#E,LBJQ!-6R3BJ!#AW0!sJ&!$d8:O!#}2D!t{'Wp+!-B5'O!#}CS!sm+Tp+!6}u$1SBK!vd6\p+04kO3SBL!vg&!wA&!vJ66!vJNM!$wx+0!#KP%!-DA0!$wx0!-69,!xc/!s`&!-6W0!0+[,!#?{2!#G\%[!#Gf'Z!$wx1BN!x//BNQBM!x/2MQBN!x/9SBO!zy&!$${B!wC'Xp!,c8&SBP!x52f!w0'V!uX$O2SBQ!t,1!wf$`p+04oO3SBR!~\'SQ!&=l9_p+04nO3SB!10i%SBU!$%j/!s>,V!$%jD!t]+BS!$%j-BU!$%j+BV!$%jz!zj/!zX+!wF+!$%jA!w27!uD+;7Q!vi,W!$%j1!v?,X!$%j/!s>,Y!$%jD!vW,W!$%j-BX!$%j+BY!$%joI!$%j4:GQBIO1SBZQ5JQBZ!zS,S!~864!~8N[Q!->>3B!'{y1!sJ&!#5\M!#8r%n!#9U'\!u,$\!xw/!x:%SB]eQB]!&>4B4c!&>#14c!&>#$4c!&>#'Q!&=|74c!&=|'4c!&=|$B^!s6,uO2SB_!s6+4fO2SB`O!#7b-4j!%3e-O2QB!$v-$!#;]'!#Fj'eQAl!#K@$oQBEQ;yQAm!1<9'?]!$rk0p!'FU9!&>N7!uB+!&>Q&4c!&>Q,4c!&>Q,4c!&>Q$Ba!s6,7O2SBb!s6,9O2SBc!s6,;O2SBd!va%!s9&?O2!ux%!$ux$4j!$ux-!t:$!tb,D!sp,!#o+%!v6%!&4O+!uQ+!v/,!sK4!$/g$ApQB!'UX1q!vH=BcQB!$0~'!#JO&eQA!$/y$ArQB!'UR9?p+04NO3!wK@BbQ!vD$!t1,!#K6&eQAr!t1%sQB!'UI0?]!t}>a!sw%!t}%!$,}'A!'RR$AtQBAQ20!$vH+YO2!$1P+AuQB@Q23!sE,X!sE0xQB!'U=3<I!#L'/?!8TQ%!tp=!x5&R!x@,!+5',!#LI&eQAx!u$%yQB>!$2R'AzQB=!$2R'A{QB<p+01_!s4$|QB;p+01[!s4$~QB!'TT&!t=%3SBeQ4oQA!&>L&4cQ4m!&?R8!$1b'BeQ!#K7&eQA!'Q+$B1QB9!t%-SO3SBfQ4oQB0Q!15I5Q4iQ<V!&A&FS!tV=fQ!#K[&eQB!&C%$B3QB8Q;GfX!w%0!#4L'B^QB_O2Q!#3s%!#;a$2!sk+3!sk%4QB7p+01K!s4$5QB6fAQ4g!vH$vQ4q!tQ+4g!#Jo'eQB!'P?~!'P?~!'P?VAh!$4e$Ah!$-5$`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0+n!s0+o!s0+p!s0'1!wO~!wO~!wO%fO1SBg!wR$f!uN%`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0'5!sN+5!sN,m!s0+n!s0+o!s0+p!s0&!#]n$Ak!#3R%!$2M$!-B2k!#j7'4!$x2[4!#tTLBh!$x2%Bh!$x21Bi!#Lz$jQBip!$5t8!#fm1!-CijSBk!$6D'!-b1k!u>'!#}=Gp!#kKD!u>3!-b15SBl!$6D3A!6>4$mQ1sQBg!$6D5!ur%yQ!sb4!s\%v!s\,!sZ'z!sZ&z!sZ;y!sZ5{!sZ&{!sZ;{!sZ5|!sZ&|!sZ;~!sZ45k!sZ%5k!sZ:22!sZ5l!sZ&l!sZ;5!sZ/!#cV&<}!tm&}!s]&!sA-~!sA&~!sA4=0!sA%=0!sA+!s>%1!s>&1!s>&SBm!#AW$!t\1!$64,AhO!$6D/AfO!$5F85!sQ25!sQ=6!sQ26!sQ=7!sQ27!sQ6Bg!&?x<!|w%!$/;Fp!||@!#4n+5!#4n[5!#4nMn!#4n&n!#4n2!+>+$BpQB!uL$!$0rKp!~[@!~V/Op!/Xg7SBqO!$6`4!&9Z$!w,$!&,@Bp!w2>!$FB%!w,,6!w,\6!w,Nr!w,'r!w,3s!w,%tQBsp!&QP8!w22!-[O1!&-t3p+03C!w,/!st$!1%|'!0nn%OVSBu!&C66!w$A!{4MQ!uI'!$7IQp!yU;!uI3!yU4OVSBv!$@2GBg!&C6<Bv!z;B!$:a:!-a2M!z;+7!z;\7!z;Nw!z;'w!z;3x!z;%yQBxp!-bi~!-bi3!&Dm5!v|A!z<MQ!uE'!$>_Vp!z<6!uE3!/&N5!$F0O!#<l,!&Dm2!#5P86QBu!$F52Bv!$F5QBl!t%77!#:ZD!/Q?M!#8{&!&<h6!w62!#4o1!$Uc3p!/Q?I!&Dj2Bq!&Dj:B5!~\-PO3QBm!sI%O2!s$EeQAi!$HL7AhQAYQAcO3SBzO1SB{!$HL+AfQA_QAdO3SB|!$HL$B{!#?;03Q=KQBz!$HL$B|O1SB}O!$HL,!s9%~QB}O2QB~!s9$z!$HL/B|QBz!$HL/!$62k!'N6-3Q5;Q5Lf3O!'N6&!s0$xO2SC!v`$SC1!#4O&wQC1O1Q5{QC0!'N6-C2!'N6%C2O!'N6&C2!'N6'C3O1SC4!s<$!s1$5p!$7V~!$7V3!$Ey+L!tO&!,9$0C6Q!$>R3C!,851!sJ&!$=O5C7Q63!s~&8Q5N!s1&9!t119Q!$>Z3C!%or1!sJ&!t17:p!$>Z<Q1NQC6QC7QC9QC:QC4Q!w#$!/g-2!y[H!$:IM!t6'!$:I~!$:I1!x7+!x/6!$G|2!x/7!$G|8C;QC8Q!ww6!$Fj2!ww7!$Fj8C<p!$;u<!ww'!sg$C<!ww<O2SC=eQC=ep!$Nv6601f0!#r_%!&KX$a!s+$X!$O$8[128pB2!$O$%pB213T!sP$6i3`2EF!s8$`!s+$Qi3a2!0lu$3ai3b2f0!s2$bi3c2F!sb%ci3d2S2!s2$di3e2S!s>%ei3f2X!s>%fi3g2X!s>%gQ1:g03kcSC>Q!0CW6!w0$!0rd%g03m@SC!#6m%g03nbSC@g040BSCAQ=M!{20!#3Jdp+!1-&kp!14t'!{6/!1=i9!{6&\p+!1;EM!y;$O;SCB!-2[%Hp!1rjIO9SCCO3SCDO1g041bSCEQ=KQCDO1SCFO1O2g043@SCGQ!s5+4^SCHg046CSCIg047gSCJg049MSCKQ=GQ!st&;2SCL!s],<OSCM!s5,=mSCN!s5,?KSCO!s5&QCFO3SCPO1SCQ!sF&@iSCRQ!s5%Q5ZO!1%O/Q58g04BLSCS!#<~%C@Q!y,5!#9Vip!y2r!y,/!1AQ:56Q57O3SCTO1Q!wj&TO1SCU!vO%GQ!s0'HQCIQCJQ!wQ&!sV$L!sD+M!s0+N!s0+O!s0+UO3SCVO1SCWO1Q59g04CkSCXQ!s6%:Q5;QC?!s4&!$3t+g04ELSCY!s?$SC!$3a%g04FnSC[!tz$VO1O1QCR!sI&\!$4:'Q!sU'QC!-n&+Q<gQ=M!s\$SC]O1Q<hQ!s-%i!s-%=7!s-%5AQ5k!s1$!s3&l!s3'<n!s0%;QC]!1/Z<Q58Q!yJA!#d2ip!yOr!yJ/!1:_;Kp!-kWNp!/Cs+;SC^!#3Q%Jp!1q[J9SC_O3SC`!z`,`O1SCa!z`+a!z`8`!z`&a!z`+a!z`+a!z`+!s0&aO3SCbO1SCc!z`$QCXQ!s1%!z[+c!z[1QCY!s:$SC!,4U%Q!zQ&b!zQ+!sD$!,/3+Q!sP,e!zQ4!tJ$f!zQ&f!zQ&f!zQ&f!zQ,f!zQ/f!zQ+fO1O;SCgO1SChO!$35$!11\&Q!s=%!7G}$!15;ZoQ5V!v3$QO1!uq$QO1Q<k!u2$PO1SCjO1Q<lQ!s-$!19}&Q!19x%g04HKSCk!#6f$9!0Y?bg04IkSCl!|h0!|t8!$lSZp!}0~04!#X+/!#=h7!|t+bp+!3>%RO;SCm!|t&!s'$Mp!1nbE9SCnO3SCo!|t,oO1SCp!|t+p!|t8o!|t&p!|t+p!|t+p!|t+!s0&pO3SCqO1SCrQ60O2Q61O2f2O2g04KKSCs!t#$HQCKQCIg04LkSCt!t5$!s[$uQ64O2Q62O2Q65O!/~u5!#6v%Cu!}{,u!}{0u!}{6uO1SCv!}{1q!}{+!sD$w!}{-!sP+w!}{0Cr!}s&r!}s&r!}s&r!}s,r!}s/r!}s+r!}s%xO1SCy!#J{-Cy!0%$6Cy!#J$6!v,35!~X$!sz$!+r;/Cz!0$x6C!+r;9f0O2!-@P-!}'G!|~~!|~Zp+04!#iF/!|~3p+04=!}'+!|~Qp+02WO;SC{!}'&!|~Gp+02EO9SC|O3SC}!}',}O1SC~!}'+~!}'8}!}'&~!}'+~!}'+~!}'+!s0&~O3SD0O1SD1Q6:O2Q6;O2f!sA$!|{,Q!|v%!sN%2Q6=O2Q6<O2Q6>!yo3<!|v,D2!|v+!s1%!|v'!s4%!|v1D2O1SD3!|v0D0!|v'!sD%4!|v,!sP+D4!|v0D!|D$h!s-&i!s-%=7!s-%!|v%D1!|v-!s3&<n!s0%;SD5O1SD6!|v/D6!/DL6D6!|vG>Q5OQ!sz%7!|v/D7!/DH6D7!sz9!/I{T!}1%CfQ6CO2Q6D!x>5CcQ6FO2Q6EO2Q6G!u/3EQCh!#3s/h!0'}6Ch!u{GGQCi!#3k/i!0'm6!#?i$!us=!/b-6=K!#3n;!#3i~!#3iXp+04!#h@/!#3i2p+04!0:Y+!#3iPp+02VO;SD8!#3n%!#3iFp+02DO9SD9O3SD:!#3n'D:O1SD;!#3n&!s0'!#3n0!sV%L!sD+M!s0+N!s0+O!s0'D;O3O1O3!00:2!00N;D<Q1NQCX!t8$<O1SD=O1QC?Q!s-%Y!s-&R!s-%!#EA$!sN%>!#EA$D>O1g04NNSD?!uJ$!sC$@O1QC[QD@!sC$OjSDA!s3$O9O2Q!#[XEQ!#[S&!z39!yw;!#tu+!yw<!#tr+!yw,!6hE1!yw7!6hE6!21#3!#[I22lp!21&0OVSDBg04QGSDCQCBp+05HO2QCCO3SDD!y/,DO1SDE!y/+E!y/8D!y/&E!y/+E!y/+E!y/+!s0%DEO3SDFO1SDG!sA%RQ!s0&!#Yf5Q!#YaX!'7|+!wJ<!1pH~!#Ya2!1pN6DC!1pN1SDH!w=,HO1SDI!w=+I!w=8H!w=&I!w=+I!w=+I!w=+!s0%DIO3SDJO1SDK!#=<+K!#=</K!#=<5KO1SDL!#=<0J!#=<'!sD$M!#=<,!sP'DM!#R12!tJ%N!#=D%N!#=D%N!#=D%N!#=D+N!#=D-N!#=D'NO1O;QDN!#Y\v!'JZ+!yJ<!/8d+!yJ,!6s51!#8g6!6s564Cp!3-f0!#Y\22np!}n/2k!yE%C^p+05JO2QC_O3SDO!yE,OO1SDP!yE+P!yE8O!yE&P!yE+P!yE+P!yE+!s0%DPO3SDQO1SDR!yE,R!yE0R!yE6RO1SDS!yE1Q!yE+!sD$T!yE-!sP'DT!yE4!tJ$U!yE&U!yE&U!yE&U!yE,U!yE/U!yE+U!#Cc$VO1SDWO!#XP1!s=%X!#XPgDG!#:=%G!#:5+FO1SDY!#:5%Y!#XP5QCk!#5K$!#XKcQ!#XF^!$&&;!#v@1!{r7!#v@+!#A[6!6|%6!#6>3!#XF2!2mc+!#:e%!{^&mp+05NO2QCnO3SDZ!{^,ZO1SD[!{^+[!{^8Z!{^&[!{^+[!{^+[!{^+!s0%D[O3SD\O1SD]!#W:0Q!#W50!#M8&!sQ$^!#W0JD^!|[,^!|[0^!|[6^O1SD_!|[1\!|[+!sD$`!|[-!sP'D`!#M80!#iP%!s-%i!s-%=7!s-%!|S&!#iP-D!#iP'!s0$;SDaO1SD!&a@&!#M8$b!#W06Db!#W0K!sz%cO!#M8-c!#W06Dc!#W0~!#W0$!$R^;!#8\+!$2l+!#?$1!11X+!#JE6!7+k6!#CL3!#W02!2ZS+!&5q%!{m&{p+05MO2QC|O3SDd!{m,dO1SDe!{m+e!{m8d!{m&e!{m+e!{m+e!{m+!s0%DeO3SDfO1SDg!#U|D!sN$h!#U|Kh!{j,h!{j0h!{j6hO1SDi!{j1f!{j+!sD$j!{j-!sP'Dj!{j1g!{j&g!{j&g!{j&g!{j,g!{j/g!{j+g!{j%kO1SDl!{j0l!#U|7l!#U|L!sz$m!{j0m!#U|7m!#U|pDU!#U|<DR!#U|ADW!u{0W!#U|6DW!#U|HD!/d8/DX!#U|6DX!#U|~!#U|'!$2a;!#D;+!$^=+!#O'1!1=71!#U|1!78J6!2O73!#U|230p!2O:0!~b%D8p+05LO2Q!#Tp$n!~b,nO1SDo!~b+o!~b8n!~b&o!~b+o!~b+o!~b+!s0%Do!#TpRp!#Tp,pO1SDqO!#Tp$q!#AY%q!}m&q!#Aa+!sN$r!#Aa%rO1Q!#Tk%!s>$sO!#Tk$sO1QDA!s-$O9O!$?N&!2AB'CDO!#`d$!2AT-DBQ1?!#R81!sM%O2!2?4$Up+04<f0ftO7i3h2H!%+M$hi3i2W3!s2$i!$4A,00!$s3$!zG&!$qC$i3j2W!'%U$j!sREk2W!$5M$k!sR=i3l2HW!sL$li3m3HT!'#l$m!t,En3HT!%1W$n!sS+1!sS52!sS$o2COpB21!3A8$`!$6N$p2DB!s;$p!s;-q2L!s;%qi3r1L!s1$r!zy$!%`I+p+032!s510!s502n!s51l!s51j!s51g!s51e!s51c!s51a!s51_!s51]!s51Z!s51X!s51V!s51Q!s51O!s51G!s51B!s51@!s51=!s5,!$:e&!s0~!s0~!s07i3s3HVqpB013!35e$U!zlEt3WI!sY%t!sSC!sL$o!{:?!sy%u2C!{f%u!sREv2L!sR%v!sREw3ALn!sS$w!sSEx3ALc!sS$x!sSEy3ALw!sS$y!sSEz3ALl!sS$z!sSE{3DYN!sS${!sSC!sL$p!sLHq!tGE|3EX!sS%|!sSE}3WA!#6u$}!sSE~3OF!sS%~!sSD403LE!uv$40!uPH_!syE14CORE!sz$1!sT'1!sT9!s+%1p!1rw%!4N-%f0O!%nK$0i425r_ref!st$2i435r_out!s5$3i444r_i!z1$44i456r!4,c'45i466r!4%L'46i476!1dj$!s6$7i485r_p!ss&8i496!1eF$!s6$9i4:6r!4<\'4:!<&/6n01125010191!/1D=fFO1i4;5c_msg!st$;i4<;!1rG,!s;$<i4=7!1rh%!s7$=i4>;!1s1,!s;$>i4?:!1sU+!s:$?i4@;!1sy,!s;$@i4A:!1tE+!s:$Ai4B8!1tf&!s8$Bi4C:!1u/+!s:$Ci4D9!1uQ'!s9$Di4E7!1up%!s7$E!<Dg9;!v2,;1!/9fCp!xs+3G!s+$F!s8$<i4F5g_wa!x9%!s;%=!s+$>i4G7g!1nj$!sC$Gi4H6g_work!s6$Hi4I6g_len!sF%I!s]$?i4J6g!xM,Ji4K7g!1p9$!s7$Ki4L6g_nle!ug%Li4M7g_!48{'4M!sn$!28g$Q!s+$@!s+$Ai4N7g!1r0$!sO$Ni4O8g!1rN%!s8$Oi4P8g!1rm%!s8$P!sa$B!s+$C!s+$Di4Q8!4+f&!sJ$!t3%!|V$2!ux%!vA$2!3CC$!uM%Ji4R7g!1uF$!s[$!tn%K!s+$L!s+$!u-%!~A$2O!s+$P!<JHp!x_,V1!/=6~!/=68!#<L$!#3Q,B0122i4S9f!1t6&!v7$Si4T!s9%!3bi&4Ti4U:f!4V`/4Ui4V5f!z8+Vi4W6f!4R1'4W!t,$Vi4X7f!zB-Xi4Y6f!zB,Yi4Z6f!zB,Zi4[6f!#3S+[i4\6f!zL,\i4]7f!zL-]i4^6f!zL,^i4_7f!zL-_i4`:f!3Mr/4`i4a9f!3T|-4ai4b!sM&!sa+bi4c!sM%!s9+ci4d7f!{&-di4e8f!{&/ei4f8f!{&/fpB013!'C|$Wi4g<f!44d14gi4h8f!{:/hi4i7f!40q+4ii4j7f!4+u+4ji4k7f!4%&+4ki4l7f!3}@+4li4m6f!3y\'4mi4n7f!3v++4ni4o7f!{{-oi4p6f!3rn'4pi4q7f!3oP+4qi4r:f!3l;/4ri4s6f!3i/'4si4t6f!3f+'4!s+$23!|Zx0!|Z~!|Z?!tT%!2P1$!|^2u1!#:2$ui4v1!w?%v!sB$9i4w2s2!s8$wi4x2s!sZ$4xo").
Qed.
