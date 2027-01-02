(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require ZApiL ZHarnessL.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage AdlerModel. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefZApi RefInflateRel RefUpdWin1 RefInflate_runA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD RefInflateSafeT RefInflateSafeH RefInflateSafeK. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateSafeS1 RefInflateSafeS2 RefInflateSafeS3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefInflateEqS RefInflateEqB InflateFrameIn InflateCall. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import ZApiOk. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZApiInstL.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA1 RefInflateSafeA3 RefInflateSafeA4.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import InflatePsi InflatePsi1 InflatePsiA1 InflatePsiA2 InflatePsiA3 InflatePsiA4 InflatePsiF3 InflatePsiA6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InflatePsiS () := KReplay.lz_vm "##DdI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<InflateState=i!s3%_state00C!t=t6ZIface3arrI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3lebC!u}~ate8is_wsize!tq,4Init9Datatypes4bool!ts?eqbK!uV?1!u9~tate:iset_whave!t8~!t8-next!t8~!t8-size!zW|5shl32!x%@!sD>8positive03!za~!za+bits!za25Logic3and00!sA82eq!~6w!tk07is_mod!z8~!z8$;!x~%indow!y#|8arr_bli!{C~!{C$9is!uA'!#3[;subC!#4@;negb!u||6wrap32!#7;=t!#7;~!#7;'!#3l~!#3l%!t6$have!uc=add!x|~!x|'length!ud~!ud'extra!~q~!~q'bitsK!#4];1K!#4]:1C:!tjq4UnpW1Z:RefUpdWin19updw_core!t:{!v'&Psi4pend!t5~!t5&9pend_keep".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Dispatch.
  Variable flush : Z.

  Theorem dispatch_psi : forall s c r, WINV (mkW s c r) -> PP (mkW s c r) (dispatch ivar_ref flush (mkW s c r)).
  Proof.
    intros s c r HW. unfold dispatch. arun2 gs_eq. cbv zeta.
    Ltac try_arm2 lem := lazymatch goal with |- PP ?w0 ((if is_mode ?s =? ?M then _ else _) (mkW _ ?c ?r)) =>
      destruct (Z.eqb_spec (is_mode s) M) as [E|?NE]; [exact (lem w0 s c r ltac:(assumption) E (PPw_refl _))|] end.
    try_arm2 (arm_HEAD_psi). try_arm2 (arm_FLAGS_psi). try_arm2 (arm_TIME_psi). try_arm2 (arm_OS_psi).
    try_arm2 (arm_EXLEN_psi). try_arm2 (arm_EXTRA_psi). try_arm2 (arm_NAME_psi). try_arm2 (arm_COMMENT_psi).
    try_arm2 (arm_HCRC_psi). try_arm2 (arm_DICTID_psi ivar_ref flush). try_arm2 (arm_DICT_psi ivar_ref flush).
    try_arm2 (arm_TYPE_psi ivar_ref flush). try_arm2 (arm_TYPEDO_psi ivar_ref flush). try_arm2 (arm_STORED_psi ivar_ref flush).
    try_arm2 (arm_COPY__psi). try_arm2 (arm_COPY_psi). try_arm2 (arm_TABLE_psi flush). try_arm2 (arm_LENLENS_psi flush).
    try_arm2 (arm_CODELENS_psi flush). try_arm2 (arm_LEN__psi). try_arm2 (arm_LEN_psi). try_arm2 (arm_LENEXT_psi).
    try_arm2 (arm_DIST_psi). try_arm2 (arm_DISTEXT_psi). try_arm2 (arm_MATCH_psi ivar_ref). try_arm2 (arm_LIT_psi).
    try_arm2 (arm_CHECK_psi). try_arm2 (arm_LENGTH_psi). try_arm2 (arm_DONE_psi). try_arm2 (arm_BAD_psi). try_arm2 (arm_MEM_psi).
    (* [comment removed for export] *)
    exfalso. unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (_ & _ & HMF & _). unfold MF in HMF.
    repeat match goal with N : is_mode s <> ?K |- _ => rewrite (proj2 (Z.eqb_neq _ _) N) in HMF; clear N end.
    cbn [orb] in HMF. exact HMF.
  Qed.

End Dispatch.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Loops.
  Variable flush : Z.

  Lemma inf_loop_psi_nat : forall m w, WINV w -> PHI w < Z.of_nat m ->
    let '(stop, w') := iterZ (Z.of_nat m) (lstep flush) (fun w0 => (SLeave, w0)) w in
    match stop with SLeave => PPw w w' | SRet _ => True end.
  Proof.
    induction m as [|m IH]; intros w HW HP.
    { exfalso. pose proof (PHI_nonneg w HW). cbn in HP. lia. }
    rewrite iterZ_step by lia. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
    unfold lstep at 1. destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW ltac:(lia)) as D.
    pose proof (dispatch_psi flush s c r HW) as Q.
    destruct (dispatch ivar_ref flush (mkW s c r)) as [u w'|w'|rc w'].
    - destruct D as [HW' HP']. specialize (IH w' HW' ltac:(lia)).
      destruct (iterZ (Z.of_nat m) (lstep flush) _ w') as [stop w'']. destruct stop; [exact (PPw_trans _ _ _ Q IH)|exact I].
    - exact Q.
    - exact I.
  Qed.

  Theorem inf_loop_psi : forall w, WINV w ->
    PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
    let '(stop, w') := inf_loop ivar_ref flush w in
    match stop with SLeave => PPw w w' | SRet _ => True end.
  Proof.
    intros w HW HP. unfold inf_loop. change (fun w0 : iw => _) with (lstep flush) at 1.
    pose proof (PHI_nonneg w HW).
    rewrite <- (Z2Nat.id (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) by lia.
    apply inf_loop_psi_nat; [exact HW|]. rewrite Z2Nat.id by lia. exact HP.
  Qed.
End Loops.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma updw_core_pend : forall s src e copy,
  pend (updw_core s src e copy) = pend s /\ is_bits (updw_core s src e copy) = is_bits s.
Proof.
  ltac2:(KReplay.run1z (kr_t_InflatePsiS ()) [] "#$YZp%1p%2p%3p'2g0000S10g001_g003<S11Q11g003Zg0047S12g005_S13Q!sN$6?S14Q12f3O1g006\S15O2g007:S16g008dS17g00:NS18f3g00<8S19g00=WS1:g00>5S1;!sd$>ZS1<f3O1O2O2Q15!s'&f3n010!s#$2!tp%=O1S1>f0O2S1?Q13Q13g00@BS1@g00@]S1A!u,%A7S1B!sG$0f0Q16Q!tZ$B^S1C!s<%Q!u4%5O1!t9$S1D!sL%Q18f5Q19Q1:Q1;O1Q1<f5!tg3S1Ef5!tj3Fg00DIS1G!tP%EkS1HQ1FO1S1IQ15f4g00GTS1Jf3Q12!s@&KO2Q1KO6!t++!s7$!w&&H1S1LQ14g00HOS1MQ1Jf!sD%1g00IoS1Nf2Q!s>$Q1Kg00JLS1O!t$&PO2O1S1QO2f2Q1Q!t|3R!sE%S!tE$O1!us'C!s%$FQ!u<$Q1IQ1Pf4Q1Jf3f!ux$RO6S1TO2S1U!sJ'T!uS$!sJ$Q1SO2Q1S!uF%S!uF0Q1Ng00L4S1V!wH-Mg00M\S1WQ1PQ!tc'X!s]&7!s%$UQ1XO2S1Y!v@&Y!uA-101S1ZO1S1[!vr$ZO1O2S1\!uE$Z!v9$WQ1[!t$&O2Q1Z!sd1!s4?S1]O1Q1B!xn$3Q1@Q!yt'N9S1^Q!sE%^!sE5ObS1_!sE&_!sE'!sB&QJS1`!sB&`!sB%O2O2O2f!zQ'4!zQ+a!{H%!t%+Q1B!wn-!{B/Q18f6!zt26!zt5bf6!xv3c!x5'HQ1c!tH$f5Q1Jf4!vn$cO1S1dO2Q1d!zb-dO2S1e!v:%6!us0Q1^Q!s@%^!s@4_!s@&_!s@'!s=%`!s=&`!s=%!v''g00S1S1f!up+!}a%!wS3!wF&!wM+S1g!tA/!sB%!wJ&S1h!tC+!s?%!wG&S1iO2S1jO2g00SLS1k!tA,O2Q1fQ1gQ1jQ!s>&^!s>-hQ1i!s>'_!s>'k!t2,O2O4O4O4S1l!x5:E!wG-E!wG%!|['2!s8$S1mO2Q1m!wG-mO2S1n!v-:Q!s@%!zV3!wG$n!zQ4!wG$n!zL4eQ!u#:f5!t~+!vb%!t}-!uv'!s/%!t},!s?&S1o!u%<o!u%<o!u%9o!u%5i201bn0112001!}y%pB2120Q1L!#3s$Q1Jf1!#6?$Q1Nf1!#6:&!#4Q'a!|],4!|]24!#:<34!|Z3pO1Q1OQ1p!sQ$1S1qO2f1Q1q!sO1!#6n$!#6u%!~?5!~61CQ!#:P16!sc&Q!~+7r!yc-r!t\&rO1S1s!~4&f3O2!uw,3!uw-!sM$tQ1s!u1%uO2f3Q1u!t03vO6S1wO2S1x!t:'w!#3;-M!x{&v!sm%yO2Q1y!xz%!s2$tO!#8^+Q!#8Y0Q1WQ1s!sa+z!sS$S1{!#8W&xQ1zO2S1|!uv&|!#7U2}O1S1~!uD$}!zH%6Q1}!t$'~!t$&O2Q1}!#8F?20O!#529!s@%!#526!s@%!#523!s=%!#521Q1D!#8$?!#8'57!zL27!#8'321f7!ws222!x},2!z+$O!s-$S23f6Q1Jf5f4O2S24!y$,4!y$,!sP%5Q23!wV$26O2f4Q2!z2327O6S28O!t:'28Q15!t,&!x}&4Q27!sj%9O2Q29!x}$!s2%!u0$:!w5%7!w55!s@$^!s@4_!s@&_!s@'!w5+!s=$`!s=%!w5,!{P1b!|#&b!}]%!zO&!wS>!wK'8!wK28!wK5;!w8-;!w8&;O1S2<f7Q1Jf6f!sM$=!w8%f0!vB'!w7$!sO$>Q2<!vK%?!w03@O6S2A!w0,AQ15!s}&!w0&5Q2@!sc%BO2Q2B!w0%!s2$>O2S2C!w0%8!w05!s@$^!s@4_!s@&_!s@'!w0+!s=$`!s=%!w0,!#=F,7!xD:!s?%!xC&S2D!t</!sB%!xE&S2E!t>+!s?%!xG&S2FO2S2GO!#<Z'!t5%2Q1fQ2DQ2G!#=A+!s>,EQ2F!#=A+7!#=A07!#=A,2H!xy<21!xN-1O1S2I!xQ$!s1$Jf6Q24f4O6S2K!wl,K!{v5f4!wk%LO2S2MQ2L!wn%LO2!xv$!st$NO2S2O!|$<O!|$<O!|$9O!|$4eQ!u`G2IQ!uP&!zh&2NQ2J!u6%PO6S2Q!ua,Q!~Y7!#KO$2RO2Q2R!u_%!s2$!uW$S!uW<S!uW<S!uW9S!uW5!#>K8!~l/!#<=$O!#GS%!~jDf8!#A4+8!s`%8O1f7Q!~08!sI-!uz%T!~03UO6S2V!v_,V!~07U!sc%WO2Q2W!v_%W!y@$!t#%S2XO!~4;!s@$!~48!s@$!~45!s=$!~43!y==f7!v-,!}X$Of7O1!{n-Y!uR,Y!y3%!{V4!}2%S2Z!xy<Z!xy<Z!xy9Z!{RP!u;>!x9,!s?,!wT%[O6S2\!uT,\!{a7[!sR%]O2Q2]!uj%]!uj0^!uj<^!uj<^!uj9^O!{eH!{y9\!{]7!#?j,!#C'1O!s8-!v9&5O2S2_Q!#?l6`O1S2a!#?J8!sB$bQ2a!vH%c!#?J$c!si3d!sE%eQ2bO!#Uo'CQ2`!#75,`O1Q2a!w}%2!#Qe$2eO2S2f!#=7$2f!#Cm2g!uF'VQ2gO1Q!t5%O2Q2g!sQ3h!wo<h!wo<h!wo9h!wo4f0Q1{!#4#9!wK'!ui'!w?/8!w?&Q2;f8!vQ3i!v9-i!z{$!s-$S2j!#4],Q1N!#?h/iO1Q2j!w3%kO2f5Q2k!t#3l!#ID$!vX$2jQ2l!vS%S2m!t[&m!v[3n!w--nO1!sY-!#Ow%!#4h5!#Ow%!#4h5!#Ow%!#4h2!#Ow%!#4h1_!#7v<!#Y<89!#Cj19!#Cj4pf9!v23q!w3-q!w3&qO1S2rf8Q1Jf7f6O2S2s!w<,6!w<-qO1Q2r!w<%tO2f6Q2t!t03u!w</rQ2u!va'v!td&w!w'-wO1!sH-x!w'%9!w'5!s@$^!s@4_!s@&_!s@'!w'+!s=$`!s=%!zz,Nf5Q2?O2S2y!w5C!w,':!w,2:!w,5z!vr-z!vr&zO1S2{f9Q1Jf8f7O2S2|!vr%f0f7!vq-zO1Q2{O2O1!vg3}!vg/{Q2}!vE'~!tF%30!vg,30O1!sH,31!vg%:!vg4!s@%^!s@4_!s@&_!s@'!vg'!s=%`!s=%O!#Gd69!w{:!s?%!wz&S32!t</!sB%!w|&S3!t>,!s?%!w~&S34O2S3!w/$k!t<,O2Q1fQ32Q35!#Gd+!s>,3Q34!#Gd+!s>&k!t,,!#Gd'36!xl<2p!xA-pO1S37!xD$!s1$8f8Q2sf6!we-38f6!wB'9!wd&:!wd-:O1!sG,;!{L;!s@%!{L7!s@%!{L4!s=%!{L0eQ!uMG37Q!u=&!zH-pO1Q38!~;$3<!uS0Q3<!u3'=!uT&>!uT->O1!sH-?!uU<?!uU<?!uU9?!uU5!#GO:5Q2TO2S3@!~6Af:!#Ax+:O1Q1Of:O1f9Q!}T8!sI-!}W63A!vC-!sL%Q3A!u}'B!vG&C!vG-C!sH0DO!}[;!s@$!}[8!s@$!}[5!s=$!}[3!xw=f9!u|,!}#$Of9O1!{=5!s>&!zx+E!uJ&F!uJ-F!sG/G!xj<G!xj<G!xj9G!{AP!uH>!x<,!s?,!{K%H!ua4Q3H!uA'I!ub&J!ub-J!sH0K!uc<K!uc<K!uc9KO!{OH!{c8!#>x:2v!u0,2v!#<V-3L!u0<L!u0<L!u09L!u04f0Q!#<L:2~!ta-~!#:P/MO!{s;!s@$!{s8!s@$!{s5!s=$!{sE39!xH-!{M0N!v=<N!v=<N!v=9NO!{+G3=!tY-=!#6L/O!tZ<O!tZ<O!tZ9O!y{IQ!#6B:3B!tt-B!#4y/P!x+<P!x+<P!x+9P!x+JE!t[-E!x+/Q!vP<Q!vP<Q!vP9Q!x+II!tY-I!#3%/R!tZ<R!tZ<R!tZ9RO!#3%[!#;z8!#O-62!#wQ%!#LU5!#wQ%!#LU5!#wQ%!#LU2!#wQ%!#LUE2w!vE;!s@%!#In7w!vE8!s=%!#4>G3!#pJ%!zs6!#pJ%!zs6!#pJ%!zs3!#pJ%!zs@3:!x{<:!x{<:!x{9:O!zWD3>!t=<>!t=<>!t=9>O!#3@]3C!w-<C!w-<C!w-9C!w-GF!uo<F!uo<F!uo9F!w-FJ!t=<J!t=<J!t=9JO1!#>Ep2v!tk;!s@%!|h8v!tk8!s=%!|hH2~!x`;!s@%!x`7!s@%!x`4!s=%!x`C!#Q9:!s@&!wI89!wI99!x`F=!t=<=!t=<=!t=9=O!|h_B!w-;!s@%!|h8B!w-8!s=%!w-CE!uo<E!uo<E!uo9E!w-FI!t=<I!t=<I!t=9IO1!#<+n!#<h`!uZ-1!#dS$?Q!#lT+=!#Vy+1=O1S3SQ15f2Q!$20$>O2Q1>O6O2S3T!#\s%2Q3TO!#rp&!$2b00!s:$1Q1Nf0!#Lw&>Q1O!t%&!#qg$3V!x\%V!#R?2W!sE%X!t6$O!$Aq1!tv'3SQ3U!tn&f0O2Q3W!tm%Y!u?,3YO1!u<-3XO2Q3X!sM%Z!s5%12Q3Z!u</!$0C1OQ17Q3Y!#Nm'!sz%!tq%O2S3[O1!sj$[!sj%7Q3[!v=%3[!#fd13\O1S3]!sT$\!sT%6Q3\!t$&3]!s{+Q3\!sa1!s4?S3!#p1%3!zm5!#p1%3!zm5!#p1%3!zm2!#p1%3!|+/!yM-g00SfS3_f3f2!w;$4S3`!tL<`!tL<`!tL9`!tL4S3aeQ3a!}U1_f4!tO%O4S3b!tM%4!tM5!s@$^!s@4_!s@&_!s@'!tM+!s=$`!s=%O2O!#ao+g00URS3cQ3_f5!tK%O4S3dO1Q3c!$;~2!s=$!$;~+f0!u006!sg%O4!u,%!$5V43_f7!sL%O4S3!$Co%!#pI4!s@%!#pI3!s=%!#pI,!t&38!t+%O4S3f!t&%!#H#4!s@%!#H#3!s=%!#H#'!sY,!v7%9!t&%O4S3g!v7%!#5b2gO!#5b-!v7,!tg$:!sg%!v7%!#977_f;!sL%O4S3!#s@%;!t12!#s@%;!tq3!sf%<!sh%O4S3i!sf%<!sf2!s=$`!s='!uW1=!sf%O4S3j!uW%=!sd2j!sd%=!uW3!tK$>!sg%!uW%_f>!sb2_f?!sI%!sG%`f?!sG%f!tR0@!sL%O4S3k!tR%@!sn2k!sd%!s=$g00W9f@Q3kf9f5f1O5f0O4i212F4pB0121i222F3!s2$!~/%2n20!#3e&12!s/&i231H!sK$3i242F2!s2$4!sW=!sR'52F1!s2$5!t'?61FpB2126i274copy!sY$7i281e!s1$8i293src!s3$9i2:1s!s1$:o").
Qed.

Lemma uw_pure_pend : forall s src e copy ch s2,
  uw_pure s src e copy ch = Some s2 -> pend s2 = pend s /\ is_bits s2 = is_bits s.
Proof.
  intros s src e copy ch s2 H. unfold uw_pure in H. destruct (is_window_blk s) as [b|].
  - injection H as <-. apply updw_core_pend.
  - destruct ch as [[b g]|]; [|discriminate H]. injection H as <-.
    destruct (updw_core_pend (iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s)))) src e copy) as [A B].
    rewrite A, B. split; reflexivity.
Qed.

Lemma lv_fin_pend : forall flush s c r,
  pend (fst (lv_fin flush s c r)) = pend s /\ is_bits (fst (lv_fin flush s c r)) = is_bits s.
Proof.
  intros flush s c r. unfold lv_fin. cbv zeta.
  lazymatch goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst snd]; unfold pend; sacc; split; reflexivity.
Qed.

Lemma lv_fin_zr : forall flush s c r,
  zr_consumed (snd (lv_fin flush s c r)) = ic_next_in c
  /\ zr_output (snd (lv_fin flush s c r)) = arr_slice (ic_outbuf c) 0 (ic_next_out c)
  /\ zr_rc (snd (lv_fin flush s c r)) = ret_model flush (wrap32 (ir_in r - ic_avail_in c)) (wrap32 (ir_out r - ic_avail_out c)) r.
Proof.
  intros flush s c r. unfold lv_fin. cbv zeta.
  lazymatch goal with |- context [if ?cnd then _ else _] => destruct cnd end;
    cbn [fst snd zret_of_icall zr_consumed zr_output zr_rc]; sacc; repeat split; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Call.

  Theorem inflate_m_psi : forall s zc ch p,
    INV s -> ZC zc -> ipure (inflate_m ivar_ref hooks_pure s zc Z_NO_FLUSH) ch = Some p ->
    zr_rc (snd p) = Z_OK ->
    PSIq (zlength (zc_input zc) - zr_consumed (snd p)) (fst p) + zlength (zr_output (snd p)) <= PSIq (zlength (zc_input zc)) s.
  Proof.
    intros s zc ch p HI Hz E Hrc. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
    unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
    destruct (Z.eq_dec (is_mode s) MEM) as [EM|NM].
    - rewrite (inf_loop_MEM Z_NO_FLUSH (W0 s zc)) in E; cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      exfalso. unfold sret in E. cbn [fst] in E. injection E; intros <-. cbn [snd zret_of_icall zr_rc] in Hrc. discriminate Hrc.
    - destruct (WINV_entry' s zc HI Hz) as [HW HP].
      assert (HB : BK (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc)).
      { unfold BK, caseA. cbn [W0 w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out]. unfold arr_make. rewrite arr_len_init.
        split; [reflexivity|]. unfold s_entry.
        assert (NS : is_mode s <> SYNC) by (intros ES; destruct HI as (_ & _ & HM); rewrite ES in HM; exact HM).
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|ET]; sacc; [split; [discriminate|]; split; [discriminate|] | split; [exact NM|]; split; [exact NS|]]; left; split; reflexivity. }
      pose proof (inf_loop_bk Z_NO_FLUSH (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc) HW HB HP) as L.
      pose proof (inf_loop_fi _ _ _ Z_NO_FLUSH (W0 s zc) (FI_W0 s zc)) as LF. (* zl14infl-r2: inf_loop_fi splits on the stop *)
      pose proof (inf_loop_psi Z_NO_FLUSH (W0 s zc) HW HP) as Q.
      destruct (inf_loop ivar_ref Z_NO_FLUSH (W0 s zc)) as [stop [s' c' r']]. destruct L as (HW' & HB' & HR'). cbn [fst snd] in LF.
      pose proof HW' as HW''. unfold WINV in HW'. cbn [w_s w_c w_r] in HW'. destruct HW' as (_ & HREG & _).
      pose proof HREG as (RN & RH & RNH & RP & RL & RPL & _ & _ & RNI & RNO).
      destruct stop as [|rc].
      + (* [comment removed for export] *)
        destruct LF as (LF1 & LF2 & LF3 & LF4). cbn [w_c w_r] in LF1, LF2, LF3, LF4.
        unfold PPw, PSI, PSIr in Q. cbn [W0 w_s w_c w_r ir_put ir_have ir_bits] in Q. destruct Q as [Q1 Q2].
        assert (Epe : pend (s_entry s) = pend s).
        { unfold s_entry. destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|ET]; [|reflexivity]. unfold pend. sacc. rewrite ET. reflexivity. }
        rewrite Epe in Q2.
        rewrite (inf_leave_eq hooks_pure) in E. unfold sbind in E.
        assert (TAIL : forall s2 ch',
                  pend s2 = pend s' -> is_bits s2 = ir_bits r' ->
                  match @sret CH _ (lv_fin Z_NO_FLUSH s2 (c_rest c' r') r') ch' with MRet q => Some (fst q) | _ => None end = Some p ->
                  PSIq (zlength (zc_input zc) - zr_consumed (snd p)) (fst p) + zlength (zr_output (snd p)) <= PSIq (zlength (zc_input zc)) s).
        { intros s2 ch' Hp2 Hb2 X. unfold sret in X. cbn [fst] in X. injection X; intros <-.
          destruct (lv_fin_pend Z_NO_FLUSH s2 (c_rest c' r') r') as [P1 P2].
          destruct (lv_fin_zr Z_NO_FLUSH s2 (c_rest c' r') r') as (Z1 & Z2 & _).
          unfold PSIq. rewrite P1, P2, Z1, Z2, Hp2, Hb2. unfold c_rest. sacc. rewrite arr_slice_length.
          replace (zlength (zc_input zc) - ir_next r') with (ir_have r') by (clear - RNH LF3; lia).
          rewrite Z.max_r by exact RP.
          unfold PSI, PSIr in Q2. cbn [w_r w_s] in Q2. clear - Q2 RNH LF3 RN RH RP. lia. }
        destruct (lv_cond Z_NO_FLUSH (s_rest s' r') (c_rest c' r') r').
        * rewrite updatewindow_pure in E. cbn [mbind fst snd] in E.
          destruct (uw_pure (s_rest s' r') _ _ _ ch) as [s2|] eqn:EU.
          -- destruct (uw_pure_pend _ _ _ _ _ _ EU) as [U1 U2]. apply (TAIL s2 ch); [exact U1|exact U2|exact E].
          -- exfalso. unfold sret in E. injection E; intros <-. unfold lv_mem in Hrc. cbn [fst snd zret_of_icall zr_rc] in Hrc. discriminate Hrc.
        * unfold sret at 1 in E. cbn [mbind fst snd] in E. apply (TAIL (s_rest s' r') ch); [reflexivity|reflexivity|exact E].
      + (* [comment removed for export] *)
        exfalso. unfold sret in E. cbn [fst] in E. injection E; intros <-. destruct HR' as [-> Hno].
        cbn [fst snd zret_of_icall zr_rc] in Hrc. discriminate Hrc.
  Qed.

  Theorem psi_call : psi_call_stmt.
  Proof.
    unfold psi_call_stmt. intros s zc ok HI Hz. cbv zeta.
    pose proof (inflate_p_pure (wans ok) s zc Z_NO_FLUSH (INV_check _ HI)) as EP.
    set (p := fst (inflate_p (wans ok) s zc Z_NO_FLUSH)) in *. clearbody p.
    pose proof (inflate_m_post2 Z_NO_FLUSH s zc (wans ok) p HI Hz EP) as [Q1 _].
    intros Hrc. destruct (Q1 Hrc) as (C1 & C2 & C3).
    split; [exact C1|]. split; [lia|]. exact (inflate_m_psi s zc (wans ok) p HI Hz EP Hrc).
  Qed.
End Call.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Harness.

  Lemma Forall_skipn' : forall (P : Z -> Prop) n (l : list Z), Forall P l -> Forall P (skipn n l).
  Proof.
    intros P n l H. revert n. induction H as [|x l Hx H IH]; intros [|n]; cbn; [constructor|constructor|constructor; assumption|apply IH].
  Qed.

  Lemma is0_bits_pend : is_bits is0 = 0 /\ pend is0 = 0.
  Proof. split; vm_compute; reflexivity. Qed.

  (* [comment removed for export] *)
  Definition ILI (N : Z) (x : istream) : Prop := INV (iz_s x) /\ 0 <= zs_total_in (iz_z x) <= N.
  Definition IM (N : Z) (x : istream) : Z := PSIq (N - zs_total_in (iz_z x)) (iz_s x) + (N - zs_total_in (iz_z x)).

  Lemma IM_nonneg : forall N x, ILI N x -> 0 <= IM N x.
  Proof. intros N x [HI HT]. unfold IM. pose proof (PSIq_nonneg_INV (N - zs_total_in (iz_z x)) _ HI ltac:(lia)). lia. Qed.

  Lemma il_step : forall N comprc x,
    0 <= N < 2 ^ 32 -> zlength comprc = N -> Forall (fun b => 0 <= b < 256) comprc -> ILI N x ->
    match ZHarnessL.il_stepP zinstL N comprc x with
    | inl x' => ILI N x' /\ IM N x' < IM N x
    | inr r => r <> ZHarnessL.IRLstuck
    end.
  Proof.
    intros N comprc x HN Hlen Hby [HI HT].
    unfold ZHarnessL.il_stepP, ZHarnessL.i_callL. cbn [ZApiL.il_inflate ZApiL.il_total_in zinstL]. unfold zil_inflate.
    set (inp := Prelim.zdrop (zs_total_in (iz_z x)) comprc).
    assert (Hinp : zlength inp = N - zs_total_in (iz_z x)).
    { subst inp. unfold Prelim.zdrop.
      unfold zlength. rewrite length_skipn. unfold zlength in Hlen. lia. }
    set (zc := mkZCall inp N (iz_z x)).
    assert (Hz : ZC zc).
    { unfold ZC. subst zc. cbn [zc_avail_out zc_input]. split; [lia|]. split; [lia|].
      subst inp. unfold bytes_ok, Prelim.zdrop. apply Forall_skipn'. exact Hby. }
    pose proof (psi_call (iz_s x) zc true HI Hz) as PC. cbv zeta in PC.
    pose proof (inflate_p_pure (wans true) (iz_s x) zc Z_NO_FLUSH (INV_check _ HI)) as EP.
    pose proof (inflate_m_post2 Z_NO_FLUSH (iz_s x) zc (wans true) _ HI Hz EP) as [Q1 _].
    destruct (inflate_p (wans true) (iz_s x) zc Z_NO_FLUSH) as [[s' zr] asked]. cbn [fst snd] in PC, Q1, EP.
    pose proof (inflate_INV' (iz_s x) zc Z_NO_FLUSH (wans true) s' zr HI Hz EP) as HI'.
    assert (Ezi : zs_total_in (zc_strm zc) = zs_total_in (iz_z x)) by reflexivity.
    assert (Ein : zlength (zc_input zc) = N - zs_total_in (iz_z x)) by (subst zc; cbn [zc_input]; exact Hinp).
    rewrite Ezi, Ein in Q1. rewrite Ein in PC.
    destruct (Z.eqb_spec (zr_rc zr) ZApi.Z_STREAM_END) as [E1|N1]; [discriminate|].
    destruct (Z.eqb_spec (zr_rc zr) ZApi.Z_OK) as [E0|N0]; [|discriminate].
    destruct (Q1 E0) as (K1 & K2 & K3). destruct (PC E0) as (P1 & P2 & P3).
    assert (ET : zs_total_in (zr_strm zr) = zs_total_in (iz_z x) + zr_consumed zr) by (rewrite K2; apply wrap64_id; lia).
    split.
    - unfold ILI. cbn [iz_s iz_z]. split; [exact HI'|]. rewrite ET. lia.
    - unfold IM. cbn [iz_s iz_z]. rewrite ET.
      replace (N - (zs_total_in (iz_z x) + zr_consumed zr)) with (N - zs_total_in (iz_z x) - zr_consumed zr) by lia.
      pose proof (zlength_nonneg (zr_output zr)). lia.
  Qed.

End Harness.
