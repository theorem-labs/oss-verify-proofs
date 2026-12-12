(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeA1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateSafeA1 () := KReplay.lz_vm "#$k\I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<InflateState2iw00!t%y=i!s3%_state!t4{5icall!t+}regs00C!t+k?Ref!t/'afeD4WINVK!xI|1I47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!ugn!ta07is_mode!t+y5CHECKC56Stdlib6ZArith6BinInt1Z2le!x5|3PHI!t'{K=POST_bind_run!x@29Datatypes4unit!x${2gs!w{zabind!uK=bool!uK|AMC!tG<negb!yb<3eqb!|1}wrapK!}U?1!tJl;!tJ&Arms8NEEDBITS!tJ@2!sD=8positive!sKI3!zi{r!t#zu!t#z9irset_out!t-l6ZIface6wrap32!{-=su!{-z6ir!uGp!|32r_lef!t+z2uc!t#y?icset_total!x\|64!x\=add!uPy<ic!uMv!w\2!#9xy:i!w[+!t/y8is!t,&!#9c;and!#9c<4la!#;h>list00!#Drx4ares!#9em!zg&9arr_slic!#D8y9ic_outbuf!t-y3w_c!#65|p!|Q{3w_!#:`l!#>x-?set_adler_check!t3xBUPDATE_CHECK_bytes!}f}!u=q!|b4tK!#I<@!#Cgx4HOLD!vR}fla!#JDz7ZSWAP32!v5x6go_bad!#5;rHMSG_incorrect_data!ym%K!#L[@!u[y8INIT!#IS0!tL8!#Jyyset!#UP}6LENGTH!u1x:arm_!t-r!#U81H5gs_eqC!#ZJ66eq_!#S#4!sB%3and!#]2~CORE!t+}REGS!t+|2MF!#48yir_hold!t+}bits!v6}WF!#8O|w!u1~eD6common!#7Mr7arr_len!{O}POST!yE}nex!#Sl}hav!#7Zy8ic_in!#Fjn!{R4HB!yCxget!#h3=!sB=3pow!#^VF1K!#8;62eq01!#8q78!#8q$_r!#ojx!#Oj$!#9]{H=!#bU&_spec!v\<>pow_pos_nonneg!#;W74True00!sj<:pow!sf&K!#SV@1I4!sj&9micromega:ZM!s1';!t#%!u}$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!uN<8B!t<&C!ww@CZ!sT$Checker_sound!sXA=!sX0C!x3<4f!#B}:2or!#ve-!~&0x!|_~6pulled!#[X~2!u3{K:!u3%!#a~|6ir_re!t'z5ir_in!v;~!v;%phi!#9\<mul!yq|5gr_eq!t,}u!t,~eH5uc!t,~H5us!t,o!yo0!#hs$!#]+};!#nZ$adler!v@|B!#a^1!wT~KC!#JM$_update!vYr!uO37HOLD!xk|9i!#Y5~te3BA!#aMy9!yl%msg!wA|9!#`L$!~7~H7aret!t/~H9POST_ARunK!#[-;!#`#l:AdlerModel;!}C&ano!#:T|9CORE_keep!#ts;6option!#AKm5ZProg3bl!#6-y=is_window_!t2|8is_wsiz!#u|{!u9'!u5~!#V?~s_w!#XL~s_lens!t+}wor!yO~code!u3~san!xFm@!#380A1;CORE_length!{c}!t-r!#H|3REGS_cview!t2|<!t2$out_re!#<Rl!#^+%3arr!#\`75proj2!sA83notK!#Z:<1!x<y3w_!#hG|4rank!#[vA2K!#[vL2!#XBC5Psatz06!sOK5!sOK7!sOK2!uf<3nat!sEC1!v+N1!#^|?3!sD@2!#]FE8!#\sD3!sIE5!sIE2!#]aH1K!#A;B!uLG3!t;I5!#4#{;abind_asso!$4yy:!$FT$!#sZo!t/7!#wto!#IP2;!$&U&!#J]~;!#P,&!#SV~8POST_arm!#>4|?!$&I+_saf!$Ye{K9REGS_ini!#t'{K;!#V}%keep!~-F:!sJ<!#k`$!~rG7!sJF1!ug|?!$\T+le!#Ikn!y=49WINV_re!$8{m!$1g-9arm!$>c$!|Z}arm!{H$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac fit3_l2_prune :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ?fit3A -> ?fit3B |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : exists _, _ |- _ => clear H
         end.
Local Ltac lia ::= first [ solve [ fit3_l2_prune; Zify.zify; xlia zchecker ] | Zify.zify; xlia zchecker ].

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma arm_BAD_safe : arm_safe BAD arm_BAD.
Proof.
  intros w0 s c r HW E HP. unfold arm_BAD. arun ur_eq. rewrite aleave_eq. cbn [POST].
  unfold WINV in *; cbn [w_s w_c w_r] in *. revert HW. sacc. intros HW. exact HW.
Qed.

Lemma arm_DONE_safe : arm_safe DONE arm_DONE.
Proof.
  intros w0 s c r HW E HP. unfold arm_DONE. arun ur_eq. rewrite aleave_eq. cbn [POST].
  unfold WINV in *; cbn [w_s w_c w_r] in *. revert HW. sacc. intros HW. exact HW.
Qed.

Lemma arm_MEM_safe : arm_safe MEM arm_MEM.
Proof.
  intros w0 s c r HW E HP. unfold arm_MEM. rewrite areturn_eq. cbn [POST]. split; [exact HW|].
  winv_open2 HW E HC HR. cbn [w_s]. destruct HMF as [Eh Eb].
  unfold INV. rewrite E. mred. rewrite Eh, Eb. split; [exact HC|]. split; [|split; reflexivity].
  destruct HR as (_ & _ & _ & _ & _ & _ & HBr & _). exact HBr.
Qed.

Lemma arm_LIT_safe : arm_safe LIT arm_LIT.
Proof.
  intros w0 s c r HW E HP. unfold arm_LIT.
  arun gr_eq.
  destruct (Z.eqb_spec (ir_left r) 0) as [L0|L0].
  { rewrite aleave_eq. exact HW. }
  arun gs_eq. arun uc_eq. arun ur_eq. rewrite set_mode_eq.
  winv_open2 HW E HC HR. regs_open HR. destruct HMF as (HCm & Hb8 & Htb).
  apply POST_ARun.
  - winv_split.
    + core_keep HC. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HC))))))))))))).
    + apply REGS_out; [exact HR | apply arr_len_set | lia | rewrite wrap32_id by lia; lia | rewrite wrap32_id by lia; lia].
    + split; [common_keep HCm|]. split; [left; exact Hb8|tables_keep Htb].
    + rewrite arr_len_set. exact HWF.
    + intros W. exfalso. exact (proj1 HCm W).
  - phi_norm E HP. rewrite (wrap32_id (ir_left r - 1)) by lia. lia.
Qed.

Lemma CORE_length : forall s, CORE s -> 0 <= is_length s < 2 ^ 32.
Proof. intros s HC. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HC))))))))))))). Qed.

Lemma WINV_regs : forall s c r r',
  WINV (mkW s c r) -> REGS c r' -> ir_out r' = ir_out r -> ir_put r' = ir_put r ->
  (MF (is_mode s) s (ir_hold r) (ir_bits r) -> MF (is_mode s) s (ir_hold r') (ir_bits r')) ->
  WINV (mkW s c r').
Proof.
  intros s c r r' HW HR' Eo Ep HM. unfold WINV in *. cbn [w_s w_c w_r] in *.
  destruct HW as (HC & HR & HMF & HWF & HWB). split; [exact HC|]. split; [exact HR'|]. split; [exact (HM HMF)|].
  split.
  - unfold WF in *. rewrite Eo, Ep. exact HWF.
  - rewrite Ep. exact HWB.
Qed.

Lemma arm_LENGTH_safe : arm_safe LENGTH arm_LENGTH.
Proof.
  intros w0 s c r HW E HP. unfold arm_LENGTH. arun gs_eq.
  pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR.
  destruct (negb (is_wrap s =? 0) && negb (is_flags s =? 0)) eqn:Cwf.
  - aflat.
    destruct (NEEDBITS_spec c 32 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    + eapply POST_bind_run; [exact EQ|]. cbv beta. aflat. arun HOLD_eq. aflat. arun gs_eq.
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_phi r r1 HP1) as PH1.
      acase Cbad.
      * aflat. arun go_bad_eq. arun aret_eq. ired. rewrite aret_eq. apply POST_ARun.
        -- winv_split.
           ++ core_keep HC. apply CORE_length; exact HC.
           ++ apply (REGS_cview c); [exact HR1 | reflexivity | reflexivity].
           ++ exact (proj2 HMF).
           ++ exact I.
           ++ rewrite Ep1. exact HWB.
        -- phi_norm E HP. lia.
      * aflat. arun INITBITS_eq. arun aret_eq. ired. aflat. arun set_mode_eq.
        apply (POST_arm DONE arm_DONE _ _ _ _ arm_DONE_safe).
        -- winv_split.
           ++ core_keep HC. apply CORE_length; exact HC.
           ++ apply REGS_init. exact HR1.
           ++ exact HMF.
           ++ exact I.
           ++ rewrite Ep1. exact HWB.
        -- reflexivity.
        -- phi_norm E HP. lia.
    + eapply POST_bind_leave; [exact EQ|].
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & _).
      apply (WINV_regs s c r r1 HW0 HR1 Eo1 Ep1). rewrite E. intros X; exact X.
  - arun aret_eq. ired. aflat. arun set_mode_eq.
    apply (POST_arm DONE arm_DONE _ _ _ _ arm_DONE_safe).
    + winv_split.
      * core_keep HC. apply CORE_length; exact HC.
      * exact HR.
      * exact HMF.
      * exact I.
      * exact HWB.
    + reflexivity.
    + phi_norm E HP. lia.
Qed.

Ltac check_tail HC HCK HR1 Ep1 HWB E HP :=
  aflat; arun ur_eq; aflat; arun HOLD_eq; aflat; arun gs_eq; cbv zeta;
  let Cbad := fresh "Cbad" in
  acase Cbad;
  [ aflat; arun go_bad_eq; arun aret_eq; ired; rewrite aret_eq; apply POST_ARun;
    [ winv_split;
      [ core_keep HC; apply CORE_length; exact HC
      | eapply REGS_cview; [| reflexivity | reflexivity]; apply REGS_out_reg; apply REGS_out_reg; exact HR1
      | exact (proj2 HCK)
      | exact I
      | rewrite Ep1; exact HWB ]
    | phi_norm E HP; lia ]
  | aflat; arun INITBITS_eq; arun aret_eq; ired; arun set_mode_eq;
    apply (POST_arm LENGTH arm_LENGTH _ _ _ _ arm_LENGTH_safe);
    [ winv_split;
      [ core_keep HC; apply CORE_length; exact HC
      | eapply REGS_cview; [| reflexivity | reflexivity]; apply REGS_init; apply REGS_out_reg; apply REGS_out_reg; exact HR1
      | exact HCK
      | exact I
      | rewrite Ep1; exact HWB ]
    | reflexivity
    | phi_norm E HP; lia ] ].

Lemma arm_CHECK_safe : arm_safe CHECK arm_CHECK.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefInflateSafeA1 ()) [] "#'jvp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g001KS11g0031S12g004OS13g005mS14g007KS15f2f1f0O3O1g008fS16g009@S17g009^S18f!sB%;<S19O3g00<XS1:g00=4S1;Q15f4f3f2O3O1Q1;f5O1O2g00>QS1<Q!tO$@8S1=f6g00@XQ11Q11f0i201spB0120O2S1>!sP%B1S1?g00CMS1@Q1=Q1@g00CmS1AQ1@!tV$EFS1Bg00EdS1Cg00FAS1Df0!sB$G_S1EO2O1Q1?!sd+H=S1Fg00I[S1Gg00J9S1HQ!s%-g00J^S1IO1O1S1JO1S1K!s2%LO1S1MO1S1N!su$?Q13!s{%KC!s1$3f0i211r!u?$1O2S1O!s>$!tL,L\S1PQ!w>$N5S1Qf0g00OUS1Rg00PlS1Sg00QIS1Tf1!u:$RfS1Uf1O1O2O1O2!t$&1!tN'!s}&TDS1VQ!xE$U]S1W!s}$WCS1Xg00XZS1Yg00Y7S1Zf0O1Q1RQ1SQ1Tf!v:$Uf2!t,'O1O2i221c!t6$2!t64ZZS1[!wb%\3S1\f0Q1XQ!t+$]TS1]!t+1!xq$Uf3!t+/!xR&!t#+1Q1@Q!x^$!t6+!s%$AQ1=!uw$_3S1^Q1BQ!xM$_QS1_Q!xP%Q1GQ!wf%`O2Q!xX%S1a!sR%!tT,4!tT%4!tP%!sN&O2Q!yp$_oS1bQ17!t_&0g00`OS1cQ!s<&g00alS1dQ!{g$cFS1eg00dfS1ff0!y+%gQ!w{$f@S1hg00g]S1i!sB'j!tU,5!tU%!{v$O1S1kO2Q1kO4f0O3i231w!v8$3!tG-i7S1lg00j\S1mf1g00lDS1nf1O!}Y&i245byte!|G%4S1oO4g00mcS1pQ1=g00o>S1qO2S1rn010!s#$20000!xE/Q!zO$Q1Qf0Q1U!u0$!y}&S1sO1S1t!sT'7!xs%o^S1u!s4$!x-2!w}%@O1Q1^Q!wO,@!sR$!x/%118S1v!x+%!ww&wf1g012WS1xf1O1!tw3n!t`%!wy&!zH'145S1yg015QS1z!x+&p!sA%7:S1{O2S1|pB!#5U$}O4S1~!se/7ZS20!s[/98S!}h$22!s[&23O4S24!t]1!z|&4S25i254hold!s9$5S26O4S27!sc'8O4S29!s4':O4!s`'!s9%!s-5S2;!w;&2<O4S2=!sb'>O4S2?Q22!tX-100!|61f0!uS'=g019XS2@g01;6S2A!v:$g01<SS2B!t<,CQ1ri262okn01126!uX06S2D!u%'Q15f5f4f3O3S2Ef5Q2Eg01>3S2F!#7c&!sO%!sL&5f2Q14Q2EO1g01?RS2G!xn$8f6O1!|U$1?nS2Hg01@IS2If7O1Q!s5$AgS2Jf6f5O2S2K!s:%CES2Lf0f7g01DaS2Mf5!s~$F?S2N!|[$4!sO%G]S2Of0!se$3Q16!t8%I9S2P!t0$1E!s='Q1h!tY%EO3pB1!w'$QO2!s$%i271z!uF$7f3Q19f2O6Q2HQ2I!sZ$2HQ2Jf5f4O2!s2$LQ19f6Q2Mf4O1Q2Nf4!t`&Q2OQ19!sP$!tE'2P!tE+!tW,5!tW0!tT'!t@&!v8%Q!v&'JXS2R!s;'!sh&T!v-&L8S2S!s8$ef6!|>$3Q!uL'g01MPS2Tf9!~#'!#<:%!}e,!}_%Df8!}N+Q!z272DQ15f8f7f6O3O5O3f0Q2If9!v8+9f8!u4&Rf:!tw28O1Q!tr+9!tr&!v9+:!v949!v96!t5&:f9!t5+;!t529!t5/:!t53;!t54:!t54Q2Tf=!vID<!vIG<f;f:!vI,Jf<f;!u0+>!u02<!u0/=!u03>!u04=!u06!t#$?!t#2=!t#/>!t#3?!t#4>!t#2Q2TfA!v/D@!v/G@f?f>!v/,RfA!tz2@!tz/A!tz3B!tz4A!tz4!ss-A!ss/B!ss3C!ss4B!ss0Q2TfE!umDD!umGDfCfB!um+!tn+C!tn/D!tn3F!tn4E!tn0f9Q2JfFfE!ul&:Q1Eg01NnS2UfFO1!s=1PLS2V!s=-!sz%YQ!sR%Q!sB,S!#69$QjS2WfGO1O2S2XO3!sr+Q1h!t+2Q1U!t#6!sM%!sB-!u_'!sz&Y!sz$g01SIS2ZQ2M!tV%N!sq-7!u7/TeS2[!s:$WfH!#A9$S2\O2g01V=S2]Q2\Q1G!#I@,LO1S2^O1O1S2_O1S2`!#80$81ipB1128!|=$]Q2Xg01VYS2a!sf'!#Ir$2bQ1MO2S2cO2!sN$YQ2c!#7I&!s$,Q2TfJ!y=DI!y=GIfHfG!y=,!vz$2UfH!w412VfI!x57I!x5%I!w4-2WfJ!w4%d!x02I!x04I!x07!u,$U!sz01e!sz'e!sz%!x'%!tL$N!sl-!x',Q!w~+K!w~'f!vq&fQ!w\%!wW1dQ!w:+e!w::!v'-J!v'7J!v'%J!v'1K!u/%g!v'2J!v'4J!v'7J!v'%J!v'1!sz&h!v'/!tL$N!sl-!v'7L!v''i!ub&i!v'8g!v',h!v'6Q2TfN!z=DM!z=GMfLfK!z=3VfL!v~7M!v~%M!v~1N!v&%j!v~2M!v~4M!v~7!ts$U!sz01e!sz'k!v~/!tL$N!sl-!v~7O!v~'l!v]&l!v~8j!v~,k!v~8!uo1N!uo%N!uo1O!ts%m!uo2N!uo4N!uo7N!uo%N!uo1!sz&n!uo/!tL$N!sl-!uo7P!uo'o!uN&o!uo8m!uo,n!uo4Q2TfR!ymDQ!ymGQfPfO!#;C2!vj$P!vj%P!vj1QO!#F>%!vg-Q!vg4Q!vg7!t^$!sB+!vg'R!vg%p!vg/Q!vg%Q!vg@S!vg'q!vF&q!vg8!u/'!t6$!vs,p!vs6!uI-R!uI4R!uI7R!uI%R!uI1S!uI%r!uI/R!uI%R!uI@T!uI's!tt&s!uI@S!uI1r!uI2Q2TfV!y<DU!y<GUfTfS!#4'11hfT!vD4U!vD7!t1$!sB+!vD'V!vD%t!vD/U!vD%U!vD@W!vD'u!uo&u!vD@V!vD1t!vD4!u5-V!u57V!u5%V!u51W!u5%v!u5/V!u5%V!u5@X!u5'w!t`&w!u5@W!u51v!u50Q2TfZ!xQDY!xQGYfXfW!xQ3UfX!v07!sw$UfY!v01Z!v0%x!v0/Y!v0%Y!v0@[!v0'y!u[&y!v0@Z!v01x!v02!ty1Z!ty%Z!ty1[!ty%z!ty/Z!ty%Z!ty@\!ty'{!tL&{!ty@[!ty1z!ty-Q2Tf^!x%D]!x%G]f\f[!#7j41hf\!ut%\!ut1]O!#7j'!uq%]!uq%]!uq@_!uq'|!uD&|!uq@^!uq1!tJ'!s=,!wv,!tS%^!tS%^!tS@`!tS'}!s~&}!tS@_!tS9_!tS0Q2Tfb!wPDa!wPGaf`f_!#SH+!uN$`!uN%`!uN'!uK,Nfa!s;$1:!s2&Q1Gg01W6S2~Q!s%/!#Lb$!s$%S30O1S31O!#H80M!sr&2]!s2&Q2aQ2b!t3+!sU+!vt7d!vt&3!sK$]Q32!vt@c!vt9c!vt4f!vtDe!vtGefdfc!vt%!#Sc%0!vd0c!vd-cO1Q!v;6d!v;-d!v;/d!v;Dg!v;'3!v;&3!v;@f!v;9f!v;2!t;:h!t;'4!t;&4!t;@g!t;9!s=,!wN%j!wNDi!wNGifhfg!#3n+!u67j!u6'5!u6&5!u6@j!u69j!u60!sY1k!sY9!s=/Tfn!ugDm!ugGmflfk!~,,!tT-m!tT9n!s=,!t8+p!t8,1@g01W[S36Q1@f0O2S37Q16!to$!sU'q!sU+f0O3!sA$!sG1s!sG12Tfu!ud:f!uR?tfsfrO3S38O5O3i292Cw!wk$9f1!tA3r!tA+S39Q21O3g01X5S3:g01XSS3;Q1=O!#xs'=Q1!#RS02=Q2DO4i2:1xpB012:S3<Q15fsfrfqO3S3=O5Q!sl'!uH&f0O3i2;1a!sX$;g01Z0frQ1Mfsfqfeg01[WS3>Q!#[P&3?Q2]!zK$bO2S3@!#@R&!sB$A!sB'c!zI$000!#mt%3B!{%'!s\$Cg01\?S3Dg01\[S3E!t,%f1O3!#qU$i2<2H!ta%<S3FQ3CQ3D!si'!t'/!sF$GQ!to%2Nfs!y1$!te+2Nft!#4B&1E!#4>+u!#4>$!tr/!t2&!tZ%2NfvO1!t^,!tX%!tU1a!sO,!sr012<g01]?S3Hg01]_S3IO1Q1bQ3IO1g01^KS3J!#{#%1^iS3K!s3'_GS3Lg01_kS3M!s;'`VS3!xV%=g01a5S3Og01aUS3PQ!sL&Q!sG'Q!sB$b9S3Q!#cH$bdS3R!|D$EO2S3Sg01cGS3TQ!s<&!w|$UO4Q1qO7Q!sx9Q!ss$Q3UQ!s^,!#bB-H!#<&2O1S3VO2!s|&O7g01cn!t$,OO2S3Wg01dPf0f2Q!}]$Q21O2!{w%g01eBf0f2O2!{k$dg01en!u;%f1O3O4S3Xi2=4__ffpB212=i2>8__varmap!s8$>i2?5__wit!s5$?Q2HQ3A!x$$MQ!tk$2f0i2@7__arith!sL$@i2A6__sat1!s6$Ai2B!s6%2!s6$Bi2C!s6%3!s6$Ci2D!s6%4!s6$DO6g01fMS3Yg01fgS3Z!$/9$Q2HQ16!}0+1F!tT$8O2S3[Q1c!w0$q!#34&0O3S3\O3!#Dh%J!s9$2S3]!#gP$gAS3^fr!s:%_!#8j&MQ2N!#~c$S3`Q3Y!#Eu%!s;%Q2NfrO1O3Q2]!s9'1YQ1M!x6$KO1S3aO2S3!}Q$!#I[,i2E2r'!{a$EO2Q!uD:3[g01haS3d!yE$\!#Fr&!u#$Q!tq%!tF-M!xU&7Q2V!$%:&3O2S3e!tC%!t='O2Q3YQ!v`@15fuftfsO3S3fO2S3g!vk0uft!vk%h!vk-t!vW%i!tj$^!vz'j!s5$!vW8s!vW$!v5/!v/DgQ!v&&h!v&+!t>%jQ!u\3Q2Tfv!#7k&!#7z&3<Q3f!#;T%!uwCvfuft!v_%k!ut0vfu!ut%l!ut-u!ue%m!ut&!v'&n!ut=t!utT!th+wfvfuO3S3oO2S3p!tk0wfv!tk%q!tk-v!t\%r!tk&!tz&s!tk=u!tk:Q2Tfx!vs7oO5O3S3tf0!u->yfxfw!vp%u!u'0yfx!u'%v!u'-x!tt%w!u'&w!s5%x!u'=w!u'4!tW;zfyfx!tW%y!tW0zfyf1O3S3z!tW-yf!~[${!tW&x!s5%|Q!#3#-1!#;c$!tc-1!tc%x!~|-1O1Q3b!tm/Tf|!vl615f{fzfy!#C?$S3}!#Rs$!u=4|f{fz!u=%~!u=0|f{f3O3S40!u=-|f4O2S41!u=&{!s5%2!u=04!u=4!$,P%{!u=-4!u=4!t-$}f5O2S4!}L%^f|!s5%4!t-05!t-45!t-%|!t--5!t-0Q2Tp+01A!vF8p+01@f~f}!vI&45f0Q2J!s=%7O2S46!t]%!s8%8O2S47!t`08!t`48!t`$!sW$!tc-8!tc2!s{'Af9O2S48!s{09!s{49!s{+A!s{-9!s{-!u^&E!u^<Dp+01Cp+01!#~&%S49f0!tU&Cf;O2S4:!tU0<!tU4<!tU+D!tU-<!tU0!sg-=!sg4=!sg+E!sg-=!sg+!u<&I!u<<Hp+01Gp+01F!u<';!#`=%!tA$?!tA4@!tA+H!tA-@!tA,1<!t6%p+01L!t;0Kp+01!x|$IO3S4<!|,%!s@,fAO3S4=f=g01j>!sN$fAf!tc$>!#3B%1!$'q'1!uP%!tR%!sB+!$+R%h!sB7U!sB%U!sB5g01kbS4?!sG$4?!sG,!sD'm?S4@!sD%@!sD+!z<'S4A!tl0B!tl+JO1O3S4B!to0B!to+J!to4B!to+!sB24?!sB$!tj%J!tj,Q4@!s?%@!s?+!tc'C!xk&!#MQ5!w<&Mp+01LfCO3S4D!#`|0T!$-i$!sg$L!u<%E!u<0E!u<+M!u<4E!u<+M!u<4E!u<+M!u<1E!u<+M!u</F!tD0F!tD+N!tc%G!tG0F!tG+N!tG4F!tG+N!tG1F!tG+N!tG'S4H!v[&R!v[<Qp+01PfGO3S4I!v[1hfH!tv+P!tv%J!tv0I!tv+Q!tv4I!tv+Q!tv1I!tv+Q!tv,K!s~0J!s~+R!s~4J!s~+R!s~1J!s~+!s?$!#3;'V!uq<!t0$T!#~|-!tO'L!tO+T!tO4M!tO+U!tO1M!tO+!s?$O2g01n[!tQ$fNfB!$5&+YQ1Yg020?S4LQ1GQ2^O1S4M!#}8+4LQ3aQ!#{y&!s7+!#|\&O2!sj%Q4LQ!s]$!t2$!s`0!s8+!sc-!s:-O3Q3:Q!#WE-3!vD$!$Th'!vJ%;Q!$G9':S4N!vU&Yp+01XfOO3S4O!#WF/p+01[!#WI%!#WD$S4PQ1<!t,%p+01ZQ1OQ4NQ4OfOQ4Og020\!#El$!$Gx%1!t005!tu3!#8G$!$Nz,!$Px&P!wx$!#}+$O1S4Q!#E2%1S4RO1S4S!xt01!$Om'VQ12Q1Wf!$U&%Q!$V'2!#}3-O1S4TO!$U$+2O!$V%/Q1[Q11Q!$Uw+Q!$Ur2!#{]-O1S4UO!$UuU!$Pv0!t%'S!t%%S!t%'V!#]/%!$PO%!$UE-Q!$U@+Q1d!zP$g!sl$!$Tg,T!su%T!su'WO2Q4W!$Tg$!t}$3S4XQ1oO4Q!$Sm3!$O`>S4Y!yj0ZQ!yY$!y<&!#<]&ZQ4SQ!sB$!#<I+!y&%Q4RfO!#49$[g022;S4\Q4R!yK04!yK9!xX:4Q!x@/S4]O1S4^!yD:!xO:!y+0!x7Y4U!#b$&4_!wzQ4VO2Q4V!wb1`!wbNS4a!wZ0b!w811QfO!y/,O!y/%O!y/'cO2S4dO3S4e!x68^Q4bQ4e!x6-Q4]!t#$O1Q!s_%fg023Z!s=&!xU'd!x5;!wI;!x5/0S4gO1S4h!x54!wXOT!wX+i!wXRUO2Q4U!wX/!wUFS4j!wM0k!vO+1W!wP&!zv&!v]+c!uj%S4l!vi&m!wJ8hQ4kQ4m!wJ%Q4g!s|$O1Q!s]+ng0259!s@'!s>&!wF4!uo%!vZ+!|%2!vc:Q!vc+o!vcRTO2Q4T!vcJS4p!v[0!u`$1\!v^&!y?&!un+!vV+r!uz,s!vY,1!#:K+>Q4qQ4sQ4rQ4sQ!$[D2Q!sg+!#:G9!v31!#7X$_Q1DQ4rO1Q!$fA,!vM'c!#7]'S4t!vMPQO2Q4Q!vM1!sQ'lQ1m!v+&Z!v+0Z!|H-S4uQ1nQ4u!#pO$O1!sl$4!w83100S4v!|g029!wB0wQ!vk'4tQ1@Q!#r&+!uz2u!uz24oO2!#r;1!sX1!u9%\!u90\O1Q!#<7&S4x!sy3_!sy&!#@'$^!zr-!we/f1!w224X!v\8^!tI0^O1Q4W!tI'y!v\$yO1S4z!v_BQ4w!z^,]!sz0]O1Q4V!sz'{!~Z&\!~Z0\!sJ0|Q1QfS!s7$S4}O3S4~!#th$F4CupdpB112F!#tj+!vp7[!tQ0[!#:p,!vm3iO2S50Q21!#Dp4!v[-`!s4,!w2+!vd$4{!vC${O1S5!y|&S52Q4w!yT+53Q15Q4x!uo&[!uo0[!xZ/54Q1QfR!s7$S55O3S56!#Ed3^!#Ed/!~<$!tv+!wC%4`Q53Q56!|_'eQ1fQ56O1O1!|i$hQ1i!s6'!#8#'S57Q56Q3!#^|$!sx%O1!}U/!sG$O3!#VF1]!u~'x!u~$xO1S58!tH,54!tC+55!t>/O3S59O1Q4w!tx$qQ15g026XS5:Q4xQ59O2S5;g0289S5<Q54!s9$Q!v4%=g029[Q59!sQ$4Q55O4g02;G!yp%4xQ5;!tR+!w,'!tT$fR!uk1>p+01JQ36Q17Q2P!zJ&O2S5?!s;&1v!s;-@Q5@!s>'!uj&!z}'5>O3S5A!#mq'1nQ5;O1Q5AO3eO9Q2R!s6%!#6T7t!#4+07!#4+-5BQ15Q5:!z%$!z/$5!#6&'eQ4|!w#+4}!|T&Q4V!w#%CO2S5DQ5<Q4|Q!s4%EQ!|`$5F!yo4_!#LU05G!xV0^Q1tQ5BQ5F!#<c%5DQ5EQ1s!tE$S5HO3S5IQ4\Q1s!sB&4}!#<`47!sx$!$s}'!ue%5!ue0J!t+-QQ4}Q1U!t2$O2S5KO3S5LO5Q!tl&7!tl,uQ5JQ5LQ2MQ5KO1S5MQ5Lg02=4S5N!sv&5K!~C5!#>B7!$+u,!$uY4wQ2MQ1QQ1QfTQ4WO2S5OQ1UQ5!#Dq&5PQ1xQ5PO1S5Q!#=q1!$u_0~Q!$tI2S5R!v+0SQ!uf/1!uf,>Q!sB$!uP$L!#=^4!ug+5!#5w25DO!#=?61!$x-+Q1v!sL&!sG%5M!uF$MO1S5T!uF4!sQ$!#4p&U!#;e>5:Q4y!{&$yQ4z!#4M,Wp!#9+-Zp!#9+&W!#7Y+!#3I$O!s<&Q4WO4O3O2S5V!uDHV!uD-PQ!w\6!sI$!t=%!#=G?5:!#9X%`!#9X/`O!#Rs,!$I}-O1S5!#<?&5XQ1mQ5X!t=$XO1S5Y!u{3_!u{0_O1Q!sd,ZO1S5[!#7i&QfV!sB$S5\!sL&Q5!v3$S5]O2S5^!v6H^O1S5_!sJ'!{>%5\!{4$!#5I%`O1S5a!xo$aO1S5b!vY6^!vY0!#3U$!$A^:f1!{]9c!#]\$!w#,a!w#0a!w#/W!w#%W!w#'d!vA'e!w#$e!tc$eO1S5f!w#3`!w#0`O1Q!sd,g!z#+1QfW!s?$S5h!sI&Q5d!v|%iO2S5jQ5<Q5gQ!s4%k!vU$h!vU$h!sr%l!#_i$i2G4Cba!#@B$G!#@B:!uj+_!uj0_!uj/!$Ry-O1S5m!u+'n!uj$n!uj$nO1S5o!uj3^!uj0^O1Q!sd'!ug/U!s<$S5p!sF&Q5m!|r'q!ybH!$:-+!y_'p!v0$p!u%'r!y\$rO1S5s!y\6q!y\'S5t!#Bn7!#;r$yQ!%+X'!yt+|!#62/u!y^$^!wi$ZQ!{u%vQ5`O3S5w!#;>3b!#;>1x!#;>/a!t?+5uQ5w!#@8'>US5yQ5^g02@5S5zO2S5{g02AOS5|Q5vQ1!s9$}!tE&~g02BoS60Q1z!ti$!t^$4!t9$@!t9,|Q2DQ5~Q1{Q!sY$DRS6!#U7${Q5~!v02!#zf&!s?$5xg02F3S62!st,q!sk%GVS63Q2IQ5yQ5:Q!#44,!#4h'!#Aa,_!y&'fV!#3^164O2S65Q1GQ2~!$680!s+'30!$6;%66!$6J/67O2S68O1S69Q2HQ2JQ5|!wf&!s}%:!vO%6;!#40'!$[=%6<O2S6=!#jl,v!u,+EO3S6>g02H1S6?!~Z+!#36'!uM-`!uM+W!~/26@O1!$=y%6AQ2HQ3D!t8&!#D>$!t8'!tM'!sh%!$wf+S6BO2S6CO2S6DO2g02IQS6E!#3s$68p+01VQ36g02K4S6Fg02KVS6GO1g02LiS6H!t3&O2S6IQ16Q6FQ6GO1Q6HQ68!s-$!sH'3e!#ES$g02NMS6J!s`-K!tm&6J!s[&J!s[3!$ER$g02OlS6L!sa-MO2S6N!uj'S!sl$L!sl$O2Q6M!sg-P!s\-O!vC+!t?%!sC,!tt-QLS6!s[/Q!tt'!s[&6!s[7RkS6R!s[-S!s['R!s[&R!uQ4!#~2$!sV&T!wp'D!sV%!sC,!v%4TJS6U!sa-VO2S6W!v%1U!v%+V!sg5UhS6X!sg-YO2S6Z!sg1X!sg+Y!sg5WFS6[!sg-\O2S6]!sg1[!sg+\!vF/XeS6^!sa-_!vF'^!vF&!sC+3eg02ZCS6`!s8$p+01!u`$a!|d$:Q1Eg02[iS6b!s`$S6!$Kt%6c!$Mq%eO?Q63Q6=Q6Dg02]IS6dQ6;!s%$<g02^mS6eQ6;!}p,Q!s6$fVQ5WfNO4O4!{i%`SS6fQ2WQ6;!uH$36Q6fQ1e!s6&O6!t5$AQ6Cg02agS6gg02bBS6h!z,,!#@i$E!%Jy$!s;$!#@P$3Q6?Q1nQ5jO1!~1'f3O3Q63Q3DQ6Bg02b[S6iQ3:!y6$hp!#;U%17!~P0a!~P0f!~K/pB0127p!$'@$hfVO1f=O6O4S6jO4!u]$2HQ!#5:$!#4b0!zI&!tt-!#73$eQ6@O2Q67O2!u+,Q6C!#|T$eQ2H!#7`%65Q5zO2S6kO1!t,,2LQ5zQ6k!$gz1!%9r&5z!wi%O3Q6B!$%L&!s{+{!sp%2JQ!#:F$!$3g$LQ18!sB$S6lQ5{Q5aQ2NQ5`O1S6m!t$+6l!s[&!%-h+!sw%!#6%/Q5l!#7N'n!%1R&!tT0g02c7S6oQ5~O1S6p!ta+1f!s9&qQ1i!s1&r!tq/6pO1S6sQ6pQ2MQ6r!ut$!s-$!ts,sQ6qQ6r!ts/6p!ts41iQ15!wW$j!w&&tQ5|Q5kQ1zO2Q5lO3S6uO1S6v!#8H/!uA,14!tp$eQ1;!yW+7Q!%A%&!s9-1:Q1Y!s%&!#{2-!}y$!#{2/!s8$!#{21!s:&g02dQS6w!#PX$f!#m:&!zU$\Q19p+01]O6S6x!t><_!t>4_!t>6!s:'6wQ19!t:$0O2S6yQ3?Q3BQ3FQ!$Qn,p+01b!#48$z!$Qt-p+01!$a#%!$Qw/p+01!$_:%!$Sn/6{!$Q}1p+01e!$R$4S6|!$R'7!sU&O!$R-1S6}p-0!wJ$!s%3g02eoS6~Q3Ig02fOS70g02g;S7!%F$$2gdS72!s1%hMS73Q17Q4MO2S74g02i6S75!sD%i_S76Q!s%$g02j>S77!#A8%78O2S79O3Q!s{$Q!sv$Q74Q!sa$!sY$7!u'$3!sA47O2O3O3S7:O3g02j]S7;O2S7<Q3HQ3IO1O3S7=Q!$TL'2kIS7>!sa$>!te%kgS7?Q17f4O2S7@f2!s@%Q!s;%6O2S7Af7Q!$U%%O4S7BO4f1Q!sl-!sR&5O2S7C!sR/f3!sG07O2S7D!sG/!#8K$!$Uw&2lES7E!$TR8!$Ti=g02liS7F!t7$F!s7%mLS7!|p$!$U#$!wW%Hg02moS7I!xI$IO2O3S7JQ!sO/3aO2S7KQ!sJ&!%87%!sO$LO3!sQ&!sF+!$Uo&2S7M!wM%Ng02nRS7OQ!t^-!s]'H!s]-!%5v$7P!s{5!#GW'!%9Z%7QO1S7RO2S7SO3S7T!tV87!%&1%O3S7!$X?&S7Vg02o9S7W!#J5$!v{;L!w:TQ3SQ3TQ7S!t9+Xg02o[S7Y!s[7f9O6S7ZO7Q!tYC!tB?!vk&U!$ZD,!wD&[O3!t]$!v_%JO2S7\!$[<&!t@'!t%GNQ3SO3g030?Q!sh+O8S7]O8O8Q3WQ3X!$Z1$!$Y}$!$Yt$i2H4__x!#oh$Hi2I4__x!#6v$Ii2J4__x!#PP$Ji2K4__x!#QD$Ki2L4__x5!s4$Li2M4__x6!s4$Mi2N4__x7!s4$Ni2O4__p!t0%O!#4Z:!#:T&!#7x+f0O2S7^!#7_$f!vI$_!#7n&f2O2S7`O2S7a!sZ0!~g$b!sK&!~3$c!sZ+!~n$dO2S7!%=p%1:Q1E!s=%ff8O2!#9L4f6!sd+!~_$g!s5+8O2S7hO2!x8,!t=%iQ2]!sk33!s\+4O2O2Q7cO2S7jQ1EO2f6!#8u0!#8%,H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!$G#$!#8r'Q3!vM$k!#;5%e!$G#'!s0$V!#9o&6Q1U!${@,Q2Vf]O1f>fpf5O;!$_^$!$_D$!$_:$!$_0$i2P!$_@$5!s6$Pi2Q2HP!s2$Q!us5Q2V!%+W%7l!#=-'!#]x%!$;4,!sI&m!#='$5z!#=''7ne!s{8Q5lO!#>%-!s6&!sz-!s8+S7oQ6wQ18Q6tO1!t$'!s}:6v!s}1!s6%!s}/!s8+!sz&oQ6u!#Ug%!t#-;!s<$!s6$i2R3PW0!v@$RO6Q1pQ!#X/+S7pQ61!s7-O6!#Z^%aQ1=Q7pO3e!s7/1!$$7,{Q2C!#zP$!%]x,S7!sn$1O3eO:!s`0!#\D/Q5~O5!sJ%!s?,~!s?$wO5g030fS7r!t@'!#]5,}!sJ&7O!~L%G!}p$@Q5tQ1{!#]r920!tO022!#]m-7s!tA$Q!#]7320Q!sB$!#qO&^Q5vg032KS7tg033lS7uQ5`!|U$!s'$S7vO3S7wg035MS7x!#]#+3!#]#1!tP$Q7wQ21Q7w!wG$@!s2%!sQ&!tT-@Q!%bD%Q!%b?&Q7!tb+yQ5^Q2AO2S7yQ5vQ!tP%zg0372S7{Q2A!tS&7vO4g038WS7|Q2AQ2B!t,%!s]'g03:9S7}Q!#]i'!#]$'!%%;+HQ!#\n17~O2S80O1S8!#J~&6:Q7tQ7uQ6<!v8-82O2S8!$Zh$RQ!sX%4Q6CO2S85O2S86Q!#Zy&80p+01VQ!#ZS380!#ZS2!#Z<-!sD%!#Z<-!#Yr480O!#Yr+!#Y`-!sc$!#Y`/!#YI-!t%%!sD0!#Y2,!sD%!#Y2-!#Xx-!sD$!#Xx/!#XV4!te'V!sE$!#X43!sE'Y!sE$!#Wj3!sE'\!sE$!#WS,!tg%!#WS,Q!#W?,Q6b!wM&7!#J`$87!#W:083Q85Q6dQ6:Q6:Q82g03;cS88!s7$<Q6eQ6:!#W>1:!#W>,O3!#W'%2WQ6:O!#W;0!%ao$6!t6$4Q6Cf3Q!#U?-81Q86!#TT2!{L$8!%d;%!ya&LQ2AQ89Q1EQ1E!#QU'2A!u$%!#TL77y!#TL+!{}$!#RY,7yO1S8:Q7yQ2MQ7vO1S8;Q2N!s1&<!t0+8:!|{'!yZ,!t#$!#R_0!{o%5l!{o/=!#Tg&8>!#Tg7Q6oQ7zO1S8?!#Tb-!s9%@Q1i!s1&A!u//8?O1S8BQ8?Q2MQ8A!#Tb$8A!#Tb,8BQ8@Q8A!u%/8?!#Tb?!w8%CQ5kQ8=O3S8DO1S8E!#TZ<7zO1!#_o'!sc$F!#Th06xQ!#RD16zQ6{Q6|Q!#PU<Q6~Q3IQ70!#OI<8O!#OI%!sG/3!se$GQ1HQ2_!#;f$Q!#P8$:O3O3Q7;O2!#OQ+!#ON&!#N[0!s+%@!#NW/2Q!#O,6!s+%Df5!sP-!#O50!#Nx,!#Nv&!#IA^!s+%J!#Mn6!%Y&$8G!u]%LO3Q!#Mk@1K!v\%!sp+P!s`%TO3S8H!#J'2!u&W!$~`$8G!srK!#Ml\P!t1+!#MIh8HQ!#M9'M!#M-V!wt:3S!wd-!t/3O8!s$%!#ML:!#MD$!#M<$!#M4$!#M+$!#L|$!#Lt$!#Ll$!#LdM7^Q7dO2Q7_O2Q7jO3!$iK$f7!#3p$7ff9O2Q7i!#Km/!#L[&!#54%I!#J}%!#K],!#K#:!#K,X7k!#JL&!#JzJ!#Js&Mfpf5O<!#Ju:!#Jk$!#Je%!uX0lQ!uM%!#J;%2A!#H8'S8J!#a@7Q8=!#I<0!s6%!#I<-!s8'S8K!#I?%8C!#I:-!s}9E!s}2E!s}4!s8'!#J;'8D!#J;01:Q1;!s<$!s6$!#J4%!#Hx/2BQ7z!#I89!#Gv$!#Ej7O5!#JJ<21!#JJ78LQ7w!#JJ>!#GO&!#JJ324!#JJ&Q!#JE-20Q23!#J@2i2S1b!tH$S01020101f0O!%1?$G!s+$S!$I+2!$9e25U!$0+6!t7$LO5O3S8MeQ8M!#L=0!$U\05R!t\$0S8NO4S8O!sc'S8P!u9$1!s]'>Q8N!sC&7!#NL'!th$8P!u|37!sl'!si$7!si'uQ26!si9!sa3I!vx59!s?$F!vx21tQ28!s@&7O6i2T3HCK!v\$T!t/&]!t/1!sn%=!t/'!sJ2!y_$!$Ez'58Q57O3!$EO&!vq%QeQ8Q!tj'=!s_'!$It75!#[y$4S8RO4!sj'!u6$!$R4,!sX$8R!sE&!y5'FQ!#PO%0!#PO$!$Gl1r!$G1+56!#S1,6O3g03=Fp!$FY%p+01JQ5?!#B<+4x!#Js'\!#HN$5@!#6o&v!sD%!$FC+!#|a+!$F8&!$F0'58!s;-3eO6Q2R!se%!$F295BQ4~!$@'+=!$DY14~!$Z>&{Q4|Q5HO3S8S!$DQ%!s:%!$DQ>!$D7$!sb&KO3S8T!$D#<8TQ5M!s+$N!sY-!$Cr:5SQ!ss/!$B428TQ4{Q8T!$Xl5!t%'!$B434{O!$5zE!sL%!$B4'!$B+351!$5X%8!$B#?4y!t;Hy!t;-!$A'54zO!$@~EX!t9G5XO1S8!$kh&Q5aQ!$>f35YO!$>a@!$>@+eQ5gQ!$<0&pB!$<$?n!tmHn!v$-rQ!$9t35o!w='W!$9oD!$9U%XQ5Z!$8'$8X!#Zt6!sU-8X!#Y=,X!#zA$8YQ5|Q5Z!$5M$8!sq'[Q!$8q%!t,'!$8q88[Q1{Q8[Q!$8l'8[!$8l9!s?$5xQ!$8g08[!#Yw+5XQ67O2S8\O1S8]!#Or%8ZQ6<O2S8^Q2HQ6>!$%,$!sg$!$$w+S8_!#YS%`O2!#YP+\p!#YP9\!#YP?\!#YPE!#4_$!#YP5\!#YP?\!#YP?\!#YP?\O!#YPD!te&!#YP:!sE&!#YP:!sE&!#YP4\!#YPB!wy$a!#YP%a!#YP1^Q8`Q6dQ8Z!x<%Q6eQ8Z!#YB08Z!$1Z0!#Y@%8!%iS$!#Y@'!s6%!#Y@%_Q6CQ6gQ!$1K/XO!$1K1!~m%3Q6?Q5f!$1F0!#Yy-!z-$!y{%!w9&v!w9&!$0:0e!$02B8YO1S8b!su,!$0&$8Y!$0&<!{J%!#Z\3!sk%!{j%!$/}0!t2%cQ8YQ5aQ!$/u,8c!sS&!#XD-Y!u<+n!#Yy;8[O1S8d!#Yy-!s9%eQ1i!s1&f!tQ0dO1S8gQ8dQ2MQ8f!#Yy%f!#Yy-gQ8eQ8f!t[0dO!#Yy<e!#4B%hQ5|Q5g!$/],8iO1S8jO!#Z%;8[!$/]3!#YsD!#7D$!#Yy=<Q7=!#Xy?!#X2%f4!$$K/8O2f8!#XN-!$%`+A!s?2!s{2C!sE/!$%I+D!s\1!#YGCg03>k!s?6!#Ve4g03?OS8kg03?oS8l!s[58k!#UM78k!#UM&!$#p&7!%~i$7OQ3!#~%&O6Q!sy:!#~:68kf:O6O6O7g03@S!sG7O5O6!#X3B7V!#YeY7XQ!$#y9;O6!#YS-]!#WTji2U4__x8!s4$U!#Wb$i2V4__p!#IW$V!zfB1!#?s/f7!#?e+!%Fg%2!%5_+!#{i-!wo$`!#{n'!%8:$8m!sJ05O2!#Xo%g!&/g/f7O2f;!#}U77O2Q7h!s}+9O2!#Xi2!#xT%7e!tx$f7!#X{kU!#Y%$!s+$V!#Y/$!#B_4!$X+$g!$X+/gO!$X+,!#Y_$!%yf%1S8n!#Bo&o!#C@+!$eL']Q8nO2S8pQ1UQ8!$V]&8qQ1xQ8q!&\&5Q8o!w[$!#Db$!sz%`O2!#~uX7!#~w%>!#[$G!#}n+!#}4'8h!#}4C8!%o>$!#Yw+!s6$!#Yw/!s8'!#Yw+i!#}468i!#Yw0!#},,8[O3S8r!#Pz+8[!#},28r!#Ya17!sL$1!#|cB8[!#|c98X!#UE2!#|^/8X!#|^38W!#|^?7sQ!#HN8!sB'!#HI&XQ5Z!#zU$8sQ7x!#I7,!#{z78sQ21Q8s!#{z+8s!#{zG8s!#Ic/!#n]$t!tK,uQ!#{u%!t_'4Q!#{p0!sS'Q!#{k-5XQ!#{J$vO1S8w!#>k%5ZQ!#{7$x!s7$RQ!sE%y!#Hb%zO2S8{!#He+vp!#He9v!#He?v!#HeE!$+|$!#He5v!#He?v!#He?v!#He?v!#HeE!te&!#He:!sE&!#He:!sE&!#He4v!#HeB!wM$!&-|%8|!#He1xQ8zQ6d!z=$ZQ82Q88Q5!#Hn&5!#Hn15Z!#{295!#Hp-5[!#Hk'y!#{,5wQ8{!#GO,tO1S8}!s@$!yO%!#z}$t!#z}4!yw%!#GG4}!z?,!#zx0!t&%~Q8tQ8;Q!#zh-~!{i'!y3-t!#Ej&!#zB=8uO1S90!#GG/!s9$1Q1i!s1&2!tQ/90O1S93Q90Q2MQ92!#GG$92!#GG,93Q91Q9!&Y]-!s]$!#GG=!}~$94Q5g!#zB$95O1S96!#G?=uO1eQ!#z72!#l7'!#kU'94!#kUC96!#8\0!s6%!#8\-!s8+!#8\'95!#kU695!#kU@8u!#8&9!#6m$!#5E7!#kU38LQ8s!#8r>!#6`&!#k39!#8r3!#k3'!#8m-!#k-`8!#k-;8TO5O3S97eQ97!tl0!#ji$8TO5S98!#ji88T!#i~298!#ji78T!#ji:!si5!sa3S!#ji94~!#ji:4~!vV%!#jbB6!t$&!#h~$!w$:F!w$&1!#n>-!tA$4vQ2:O!x2$4sO5S99!t]0!sE$!sC&!uY,Z!vD$9!#>l2!#o:04p!#eW$S9:O4S9;!t1'!wL39!t-:!s~+!sa&n!#@,4!u;+h!tz$j!&vw%9<O4S9=!s\$m!v~24hQ9<!s@&!t?<!sa%f!t?>!xS$4a!t?'>O4S9?!s\$e!t?3^Q9>!s@&!t?<!sa%[!t?>S!sr$Y!t?'@!wy&OO5S9A!t?1SQ9@!sC&!wy3AO3S9BeQ9B!zJ1=!ss'!sp$3!tL'OQ2<!sp,i2W3PH!yg%Wi2X2_!#Nv$Xi2Y3El!$Ls$Yf1f0O2n20!}\%1012!}e&i2Z1!sX%Zi2[3E!$MM%[!sX=!sS'\3Eo!sS%\!sS?212Z!ue&L!v~0!uV&!#su&i2]3Hb!sw%]i2^3Hn!s3%^!tYE_3HP!sS%_!sSE`3HR!sS%`!sS+1!sS;a2EQ!s2$a!sREb2r!s~%b!sR712:!sR+f0O1!%~p;k!%~p&l!%~p'!%}:$n!%~p4!sj;p!sj'q!sj+!%|9$s!sj2Q!%{G83u!sg'v!sg+!%zu$x!sg+!sY3y!sY'z!sY+!%yw$|Q2!&'|&1O!&'|21!#>7%!sz&!%y023~!s|&40!s|'!%x^$!%xU$!%x,+!s|14!s|12HQ!%x4$!%x'$!%w[+!s\15!s\-Q45f0Q!%w3$!%w#$!%vT+!s\18!s\/2HQ4!&Ai'!%v,$!sT1!&|t&O2Q49f0Q!%uW$!%u++!sT1<!sT,!sL+=!sL4=!sL&Q4;!&A&%N!&y|$!sL0@!sL&g03A!#xi$=p!%t-,4<Q4=f=Q4>Q!%qc$4BQ4CQ14Q4DO1f0Q4EQ!%n%$4GQ4H!s?$I!s?%JQ4Kg03B`p+0!%ov$Sp+01RfJp+01NfBf5f1!$s2&9!t]$Lf0p+01UQ2M!sV$!#V8'S!#E4$Lf1p+01VQ2MfL!#V8$LO1O4!#YP&0127!'+]$!tB$!sm&R!sm+RO1O4f0i2c1X!sT$c!$mU%TO!t#$PO6O9!s?$!sE%!#5F20!~=3!s+$\!sL?212ZO9i2d3Hh!~f%!'4:$]!#4AB!s+$_!sLH`!sLHa!sLH!#4TGn21!sD'2!s/$!s'$i2e1o!uh$e!#7v,?Q2DQ3=!#Ar2NQ2>!s@&!#EJ&9!zT$@Q39!$'H+@Q1=ft!#FQ%3=Q21Q3=!#V3+3=!#V3,ft!#Gi73=!#V0'fs!#K/%C!&F,%9D!#V,$!&F>%!#V&+ftQ!sK%!#U}-fs!#U|$9EO1S9!{\$2J!s_$2S9G!s5$RQ!sC%HQ!%-h0!&Ic&!#Lm+!&HZ&3S9I!#x<%9JO2S9KO2S9LO2S9MQ6EfsQ9EfiQ3!#VQ-!&EZ%!#Ve09E!sB,!$,]'6J!sR,!#Vn$!sM%J!sM1!#Vh&!sS%S9N!#3%+!#W&&9!$9k$9N!s\-P!t'02P!t'%!s=&!tR,!sM16!sM&6!sM3R!sM1!vi%!s='!%,b,!sM01D!sM%!s=&!uH3U!uH'O!uH3U!uH+O!s\4X!s\'P!s\3X!s\+P!s\4[!s\'Q!s\3[!s\+Q!uf-^!uf1^!uf&^!u?'6`fsfiO!&-I'EQ6b!yu&R!#XJ$9R!#XJ09GQ9Lfe!s1$HQ9Kfa!%&{%9JQ6if\!#WZ$!#TV$9FQ9M!#Ua+9CO1S9S!s@$!{1%LQ2AQ9CQ2Mfq!#6j$q!#U:,2A!|Q%Q9JO!#VT-!si218!t$&T!sq=9T!sq&!y],!'2S'!|&'O!#W`49DO1S9U!#W`-!s9%VQ1i!s1&W!#W`/UO1S9XQ9UQ2MQ9W!#W`%W!tY/XQ9VQ9W!t[0UO!#W`:ft!#3V%Y!&T2%9ZO1S9[O!#W];9D!#W]'ftO!%$U/!s6'!#WJ6!y@&!#WI&!s5%!#WH,!s7+!%$D4foQ19fpO6!t#9r!t#1r!t#3!s7&S9\!%$50!%$27!&RS$!&Rz/!#`s$!&Rz1w!s{%!#o}-!&Rz2x!&RzJx!sr212!$9v$!s%'!$U0%!#{38@f2!#z6,1!#{-%3O2!$TJhN!$O9+!$u`&S9]!#vo'9]!#vkT!uR0!x@%7a!#t:,3O!#to&8m!s=-4!v@0!#t,5f0!#qG$x!}V%!s,$V!wL$5O!$pp$!#qA$A!s+$!#qG4!$MC&!y>%!$M3,!s>018Q9Y!#_wD[!zS0!s6&!#_w/!s8'!#_w+Z!#_w7Z!#_w4ft!#>]$!}B$!#_+&f!%`q'!#_q;3=!#_q&!sS%8LQ3=!sh&!#@N$!#Zp99!#Zp$i2f3RNO!sQ$fi2g3RN!xH%g!#QTDh3RI!$Tr$h!sSEi3RH!t5%ii2j2RB!s2$j!s_C!#R%Dk3RP!#}~$k!sSEl2R!sR%l!sREm2RP!s2$m!sREn3RN!{~%n!sSEo2R!sR%o!sREp2R!w%%p!sR=i2q7HR_copy!xC$qi2r3HW!w$%ri2s3HWF!s3$s!wnEt3HM!sS%t!sSEu2H!$PG$u!sREv2HC!s2$v!sR=i2w2HW!u;$wi2x3H!$xh%xQ2Tf6Q1!#fV8!$#X%D!#Rs&2O!&hh;2E!$OX+!sw$g03DDS9^Q2E!|D$!tp$Qi2y1E!s1$y!s+$!'_G$!#M@$!&&:%i2z2w!uS%zg03EcQ19Q9^O2eo").
Qed.

Lemma fixedtables_tables : forall s, tables (fixedtables s).
Proof. intros s. unfold tables, fixedtables. sacc. cbn [cpok]. repeat split; reflexivity. Qed.

Section TypeArms.
  Variable iv : ivariant.
Variable flush : Z.

  Lemma arm_TYPEDO_core : forall M, (M = TYPE \/ M = TYPEDO) -> arm_safe M (arm_TYPEDO iv flush).
  Proof.
    intros M HM w0 s c r HW E HP.
    assert (HR2 : rank M = 2) by (destruct HM as [-> | ->]; reflexivity).
    assert (HW' : CORE s /\ REGS c r /\ (common s /\ ir_bits r < 8) /\ ir_out r = arr_len (ic_outbuf c) /\ (is_wbits s = 0 -> ir_put r = 0)).
    { destruct HM as [-> | ->]; [winv_open2 HW E HC HR | winv_open2 HW E HC HR]; repeat (split; [assumption|]); assumption. }
    clear HW. destruct HW' as (HC & HR & [HCm Hb8] & HWF & HWB). regs_open HR.
    assert (HP' : 64 * ir_have r + 8 * ir_bits r + 8 * ir_left r + 2 <= PHI w0).
    { unfold PHI in HP. cbn [w_s w_c w_r] in HP. rewrite E, HR2 in HP. exact HP. }
    clear HP.
    unfold arm_TYPEDO. arun gs_eq. acase Clast.
    -
      arun BYTEBITS_eq. rewrite set_mode_eq.
      pose proof (land7_mod (ir_bits r) ltac:(lia)) as L7.
      assert (Hm8 : 0 <= ir_bits r mod 8 <= ir_bits r) by (split; [apply Z.mod_pos_bound; lia|apply Z.mod_le; lia]).
      apply POST_ARun.
      + winv_split.
        * core_keep HC. apply CORE_length; exact HC.
        * apply REGS_drop; [exact HR|]. rewrite L7. exact Hm8.
        * common_keep HCm.
        * exact HWF.
        * exact HWB.
      + phi_goal. rewrite L7. rewrite wrap32_id by lia. lia.
    -
      aflat.
      destruct (NEEDBITS_spec c 3 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
      + eapply POST_bind_run; [exact EQ|]. cbv beta.
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_phi r r1 HP1) as PH1.
        pose proof HR1 as (_ & _ & _ & _ & _ & _ & [RB1 RHO1] & _).
        aflat. arun BITS_eq. aflat. arun us_eq. aflat. arun DROPBITS_eq. aflat. arun BITS_eq. sacc.
        rewrite (wrap32_id (ir_bits r1 - 1)) by lia.
        assert (HRd : REGS c (irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 1)) (ir_bits r1 - 1))).
        { rewrite <- (wrap32_id (ir_bits r1 - 1)) by lia. apply REGS_drop; [exact HR1|lia]. }
        assert (HRdd : REGS c (irset_bits (irset_hold (irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 1)) (ir_bits r1 - 1))
                                 (Z.shiftr (Z.shiftr (ir_hold r1) 1) 2)) (wrap32 (ir_bits r1 - 1 - 2)))).
        { apply (REGS_drop c (irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 1)) (ir_bits r1 - 1)) 2); [exact HRd|]. sacc. lia. }
        revert HRdd. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia. intros HRdd.
        assert (Hb8' : ir_bits r1 - 1 - 2 < 8) by lia.
        acase Ct0; [|acase Ct1; [|acase Ct2]].
        *
          aflat. arun set_mode_eq. arun aret_eq. ired. rewrite DROPBITS_eq. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
          apply POST_ARun.
          -- winv_split.
             ++ core_keep HC. apply CORE_length; exact HC.
             ++ exact HRdd.
             ++ common_keep HCm.
             ++ rewrite Eo1. exact HWF.
             ++ rewrite Ep1. exact HWB.
          -- phi_goal. lia.
        *
          aflat. arun us_eq. aflat. arun set_mode_eq.

          unfold fixedtables.
          acase Cz.
          -- aflat. arun DROPBITS_eq. aleave. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
             winv_split.
             ++ core_keep HC. unfold fixedtables. sacc. apply CORE_length; exact HC.
             ++ exact HRdd.
             ++ split; [common_keep HCm|]. split; [exact Hb8'|]. unfold fixedtables. tables_keep (fixedtables_tables s).
             ++ rewrite Eo1. exact HWF.
             ++ rewrite Ep1. exact HWB.
          -- arun aret_eq. ired. rewrite DROPBITS_eq. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
             apply POST_ARun.
             ++ winv_split.
                ** core_keep HC. unfold fixedtables. sacc. apply CORE_length; exact HC.
                ** exact HRdd.
                ** split; [common_keep HCm|]. split; [exact Hb8'|]. unfold fixedtables. tables_keep (fixedtables_tables s).
                ** rewrite Eo1. exact HWF.
                ** rewrite Ep1. exact HWB.
             ++ phi_goal. lia.
        *
          aflat. arun set_mode_eq. arun aret_eq. ired. rewrite DROPBITS_eq. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
          apply POST_ARun.
          -- winv_split.
             ++ core_keep HC. apply CORE_length; exact HC.
             ++ exact HRdd.
             ++ split; [common_keep HCm|]. lia.
             ++ rewrite Eo1. exact HWF.
             ++ rewrite Ep1. exact HWB.
          -- phi_goal. lia.
        *
          aflat. arun go_bad_eq. arun aret_eq. ired. rewrite DROPBITS_eq. sacc. rewrite (wrap32_id (ir_bits r1 - 1 - 2)) by lia.
          apply POST_ARun.
          -- winv_split.
             ++ core_keep HC. apply CORE_length; exact HC.
             ++ eapply REGS_cview; [exact HRdd|reflexivity|reflexivity].
             ++ exact (proj2 HCm).
             ++ exact I.
             ++ rewrite Ep1. exact HWB.
          -- phi_goal. lia.
      + eapply POST_bind_leave; [exact EQ|].
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & _).
        unfold WINV. cbn [w_s w_c w_r]. rewrite E. split; [exact HC|]. split; [exact HR1|]. split; [|split].
        * destruct HM as [-> | ->]; mred; (split; [exact HCm|lia]).
        * destruct HM as [-> | ->]; mred; rewrite Eo1; exact HWF.
        * rewrite Ep1. exact HWB.
  Qed.

  Lemma arm_TYPEDO_safe : arm_safe TYPEDO (arm_TYPEDO iv flush).
  Proof. apply arm_TYPEDO_core. right; reflexivity. Qed.

  Lemma arm_TYPE_safe : arm_safe TYPE (arm_TYPE iv flush).
  Proof.
    intros w0 s c r HW E HP. unfold arm_TYPE.
    destruct (iv_flush_exits iv && ((flush =? Z_BLOCK) || (flush =? Z_TREES))).
    - rewrite aleave_eq. exact HW.
    - exact (arm_TYPEDO_core TYPE (or_introl eq_refl) w0 s c r HW E HP).
  Qed.
End TypeArms.
