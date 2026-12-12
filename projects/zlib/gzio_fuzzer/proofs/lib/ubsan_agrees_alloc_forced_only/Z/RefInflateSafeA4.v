(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeA4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 481 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateSafeA4 () := KReplay.lz_vm "#$sLI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<InflateState2iw00!t%y=i!s3%_state!t4{5icall!t+}regs00C!t+k?Ref!t/'afeD4WINVK!xI|1I47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!ugn!ta07is_mode!t+y5EXTRAC56Stdlib6ZArith6BinInt1Z2le!x5|3PHI!t'{K=POST_bind_run!x@29Datatypes4unit!x${2gs!w{zabind!uK=bool!uK|AMC!tG<negb!yb<3eq!sC=4land!u$y8is_flagsK!}t?2!sD=8positive!sKI3!t6@1!z&{r!w?=ltb!#4Jzr_hav!#4Jy9is_length!t-l;!t-&Arms7hcrc_on!t'x9crc_input!v:y4aretK!#5,@!z%{ur!t#y:irset_next!t/~t!zpq6ZIface6wrap32!}:=su!#5p=add!}W}!vn}2u!#;#y;iset!~Z&K!#;,@2!sFB1!~=x8set!#Bt}4NAME!u/yarm_!t+p!u/06ale!|lo!#C]1H5gs_eqC!#Ho66eq_!#AL4!sB%3and!#KW~CORE!t+}REGS!t+|2MF!#4%|hol!#5/}bits!v6}W!v6z8is_w!u1p!}81ir_!#?\n!v636common!#P@=t!uO}o!uOn!#=O%7arr_len!u'y9ic_outbuf!~}}POST!zi{!#FB~!}z$lef!zj}2HB!yExget!#CR<pow!#P4F!#?~l@!ul1A1;CORE!#MPr!#<x3us_eq!|D{!#B=s!u53;!t0'!u;o!#\s28POST_armC:!xZz4:HeaderArms=!#Ca&_safeK!#A>;1!uf|9!z7$keepK!#dq:1!#]L;6option!#C,m5ZProg3blk!zey=is_window_!t2|8is_wsiz!#YY}!u9%!u5~!#[h|!t,$!#R>|7is_wrap!t+}lens!u2~or!zU~code!u3~sane!#<T;>pow_pos_nonneg!#O[74True00!sj<:pow!sf&!#VB<list01I4!sj&9micromega:ZM!s1';!t#%!ut$!#s&-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!sMI5!t?E7!#l9=N02!v^<8B!uL&C!yO@CZ!sT$Checker_sound!sXA=!sX0C!yC<4fi!#p]m!#=~2;!#Oj$_keep!#3f}heck!#[178!#[1$_!#hVy3w_s!t$|c!t$|!#r_=mul!x{{D4rank!#6?A2K!{<@!#6?/2!}tD5Psatz06!sOK5!sOK7!sOK!#hC<3nat!sEC1!v+N1!#8}?3!sD@2!#7GE8!sJF3!#6#D!uh=!#IM&2!#7;H!#8TE!t]F5!$4Hx4are!$4G}H5gr_eq!}}<8ltb_spec!#?I;8BoolSpec!#?m3!#N@&x00K!v:~!#yiy:iset!#8_$!#Ph9x!tI}crc32_up!#<>l!#\:%9arr_slic!#M4l!#Uv3!#=A&hcrc!u6s3arr!|wy7codeptr!zk{!$A]11!#?L;trans!sD87f_equal!|\~02!t'~03!|>y6wset!#Avm!|:'!$&>$_id!#:OE:!sJF7!sJ<!#LL$!#<'F!#:KE4!#8{|u!#8{@eq!#8{A7reflect!|s{!$I>%1!tq<7add_0!#F6=7sub!sG$!}773not!#;'75False00!#8x7!#Uk$!~O99!s_$_!#MP}H7aret_eq!#E?J4!yx>3Pol01!$>k?3!u?|9!$'o$!#j\~;abind_asso!#:Yl!$<R/arm_!$L-$!u:{8arm_saf!$N<|LEN!v;x8NEEDBITS!t+x4HOLD!t$yCRC2!v0yINIT!v0$!#r+~!#r+&>!z[+!yVq!~#3=!xV'!#8{6!#H+%or!#Lc}6pulle!#]C|:!t-%!$+jo!#A$0ir_re!t'z5ir_in!v;~!v;%phi!#;:|HOLD_eq!|E~!|E,9hcrc_st!#bwm!#EX%5wrap8!#@:;6shift!$LH~t_!$8D|!$LH&!$<^n!$&Q3!#6>&!#>sn!wc&<!#J=%rang!#6&{K9REGS_init!#G{;:comparison!#EX3!sL9!#dJN!#CV{K?!$cv+!$HPp!$3d39WINV_reg!#S^,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#y7<;le_preorder!#>lw!#E3%LEN".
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

Definition canon_b (a : Z) : bool := (0 <=? a) && (a <? 2 ^ 32) && (lo16 a <? ABASE) && (hi16 a <? ABASE).
Lemma canon_b_ok : forall a, canon_b a = true -> adler_canon a.
Proof.
  intros a H. unfold canon_b in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2]. apply andb_prop in H as [H0 H1].
  apply Z.leb_le in H0. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. apply Z.ltb_lt in H3. unfold adler_canon. lia.
Qed.
Lemma adler_canon_0 : adler_canon 0.
Proof. apply canon_b_ok. vm_compute. reflexivity. Qed.

Lemma gz_magic_crc_canon : adler_canon (icrc32_upd icrc32_init [31; 139]).
Proof. apply canon_b_ok. vm_compute. reflexivity. Qed.

Lemma hcrc_on_flags : forall s, hcrc_on s = true -> is_flags s <> 0.
Proof.
  intros s H F. unfold hcrc_on in H. rewrite F in H. cbn in H. discriminate H.
Qed.

Lemma common_hcrc : forall s s1 s', common s -> hcrc_on s1 = true -> is_flags s1 = is_flags s ->
  is_wbits s' = is_wbits s -> is_flags s' = is_flags s -> common s'.
Proof.
  intros s s1 s' [W F] Hh E1 E2 E3. unfold common. rewrite E2, E3. split; [exact W|].
  intros F0. exfalso. apply (hcrc_on_flags s1 Hh). rewrite E1. exact F0.
Qed.

Lemma CORE_wbits : forall s v, CORE s -> is_wbits s = 0 -> v <> 0 -> CORE (iset_wbits s v).
Proof.
  intros s v HC W Hv. pose proof HC as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
  destruct (C9 W) as [N Wr]. pose proof (C1 N) as Z0.
  unfold CORE. sacc. rewrite N, Z0. repeat (split; [first [assumption | congruence | lia] |]). lia.
Qed.

Lemma scan_zero_spec : forall input next have, 0 < have < 2 ^ 32 ->
  let '(copy, _) := scan_zero input next have in 1 <= copy <= have.
Proof.
  intros input next have Hh.
  assert (GEN : forall m k l, 0 <= k < have -> have - k <= Z.of_nat m ->
    let '(copy, _) := loopZ (Z.of_nat m)
        (fun cl : Z * Z => let '(copy, _) := cl in
           let len := arr_get input (next + copy) in
           let copy := wrap32 (copy + 1) in
           (negb (len =? 0) && (copy <? have), (copy, len))) (k, l) in k + 1 <= copy <= have).
  { induction m as [|m IH]; intros k l Hk Hm; [cbn in Hm; lia|].
    rewrite loopZ_step by lia. cbv beta iota zeta.
    rewrite (wrap32_id (k + 1)) by lia.
    destruct (negb (arr_get input (next + k) =? 0) && (k + 1 <? have)) eqn:C.
    - apply andb_prop in C as [_ C]. apply Z.ltb_lt in C.
      replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
      specialize (IH (k + 1) (arr_get input (next + k)) ltac:(lia) ltac:(lia)).
      destruct (loopZ _ _ _) as [cp ln]. lia.
    - lia. }
  unfold scan_zero. specialize (GEN (Z.to_nat have) 0 0 ltac:(lia) ltac:(lia)).
  rewrite Z2Nat.id in GEN by lia. cbv zeta in GEN. exact GEN.
Qed.

Section HeaderArms.
  Variable iv : ivariant.
Variable flush : Z.

  Lemma arm_HCRC_safe : arm_safe HCRC arm_HCRC.
  Proof.
    intros w0 s c r HW E HP. unfold arm_HCRC. arun gs_eq.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    pose proof (CORE_length s HC) as HL0.
    acase Cf.
    - aflat.
      destruct (NEEDBITS_spec c 16 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
      + eapply POST_bind_run; [exact EQ|]. cbv beta iota.
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_phi r r1 HP1) as PH1.
        aflat. arun HOLD_eq. aflat. arun gs_eq. acase Cbad.
        * aflat. arun go_bad_eq. arun aret_eq. rewrite aret_eq. apply POST_ARun.
          -- winv_split.
             ++ core_keep HC. exact HL0.
             ++ eapply REGS_cview; [exact HR1 | reflexivity | reflexivity].
             ++ exact (proj2 HCm).
             ++ exact I.
             ++ rewrite Ep1. exact HWB.
          -- phi_norm E HP. lia.
        * aflat. arun INITBITS_eq. arun aret_eq. aflat. arun set_adler_check_eq. rewrite set_mode_eq. apply POST_ARun.
          -- winv_split.
             ++ core_keep HC. exact HL0.
             ++ eapply REGS_cview; [apply REGS_init; exact HR1 | reflexivity | reflexivity].
             ++ split; [|cbn; lia]. split; [exact (proj1 HCm)|]. intros _. exact adler_canon_0.
             ++ rewrite Eo1. exact HWF.
             ++ rewrite Ep1. exact HWB.
          -- phi_norm E HP. lia.
      + eapply POST_bind_leave; [exact EQ|].
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & _).
        apply (WINV_regs s c r r1 HW0 HR1 Eo1 Ep1). rewrite E. mred. intros _. split; [exact HCm|].
        intros F0. rewrite F0 in Cf. discriminate Cf.
    - arun aret_eq. aflat. arun set_adler_check_eq. rewrite set_mode_eq.
      assert (F0 : Z.land (is_flags s) 512 = 0) by (destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0); [assumption|discriminate Cf]).
      apply POST_ARun.
      + winv_split.
        * core_keep HC. exact HL0.
        * eapply REGS_cview; [exact HR | reflexivity | reflexivity].
        * split; [|exact (Hb8 F0)]. split; [exact (proj1 HCm)|]. intros _. exact adler_canon_0.
        * exact HWF.
        * exact HWB.
      + phi_norm E HP. lia.
  Qed.

  Lemma POST_name_like : forall w0 flag s c r M (K : bool -> AM unit),
    WINV (mkW s c r) -> is_mode s = M -> (M = NAME \/ M = COMMENT) ->
    (forall w', WINV w' -> POST w0 (K false w')) ->
    (forall s' r', CORE s' -> REGS c r' -> common s' -> is_mode s' = M -> is_wbits s' = is_wbits s ->
                   is_length s' = is_length s ->
                   ir_bits r' = ir_bits r -> ir_hold r' = ir_hold r -> ir_out r' = ir_out r -> ir_put r' = ir_put r ->
                   ir_left r' = ir_left r -> 0 <= ir_have r' <= ir_have r ->
                   POST w0 (K true (mkW s' c r'))) ->
    POST w0 (abind (name_like flag) K (mkW s c r)).
  Proof.
    intros w0 flag s c r M K HW E HM KF KT.
    assert (HW' : CORE s /\ REGS c r /\ (common s /\ ir_bits r < 8) /\ ir_out r = arr_len (ic_outbuf c) /\ (is_wbits s = 0 -> ir_put r = 0)).
    { pose proof HW as HW1. destruct HM as [-> | ->]; [winv_open2 HW1 E HC HR | winv_open2 HW1 E HC HR]; repeat (split; [assumption|]); assumption. }
    destruct HW' as (HC & HR & [HCm Hb8] & HWF & HWB). regs_open HR.
    unfold name_like. aflat. arun gs_eq. acase Cf.
    - aflat. arun gr_eq. acase Ch0.
      + arun aret_eq. apply KF. exact HW.
      + apply Z.eqb_neq in Ch0. aflat. arun aget_eq. cbn [w_s w_c w_r].
        pose proof (scan_zero_spec (ic_input c) (ir_next r) (ir_have r) ltac:(lia)) as SZ.
        destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len]. ired.

        assert (STEP : exists ck, (if hcrc_on s then crc_input copy else aret tt) (mkW s c r) = ARun tt (mkW (iset_check s ck) c r)
                       /\ (hcrc_on s = false -> ck = is_check s)).
        { destruct (hcrc_on s).
          - eexists. split; [reflexivity|]. intros X; discriminate X.
          - exists (is_check s). split; [|reflexivity]. unfold aret. f_equal. destruct s; reflexivity. }
        destruct STEP as (ck & STEP & Hck).
        aflat. eapply POST_bind_run; [exact STEP|]. cbv beta iota. aflat. arun ur_eq.
        assert (HCm' : common (iset_check s ck)).
        { destruct (hcrc_on s) eqn:Hh.
          - eapply (common_hcrc s s); [exact HCm | exact Hh | reflexivity | reflexivity | reflexivity].
          - rewrite (Hck eq_refl). common_keep HCm. }
        rewrite (wrap32_id (ir_have r - copy)) by lia.
        acase Clen.
        * arun aret_eq. apply KF.
          unfold WINV. cbn [w_s w_c w_r]. sacc. rewrite E. split; [core_keep HC; apply CORE_length; exact HC|].
          split; [regs_solve RIN|].
          split; [destruct HM as [-> | ->]; mred; (split; [exact HCm'|exact Hb8])|].
          split; [destruct HM as [-> | ->]; mred; exact HWF|]. exact HWB.
        * arun aret_eq. apply KT; try reflexivity.
          -- core_keep HC. apply CORE_length; exact HC.
          -- regs_solve RIN.
          -- exact HCm'.
          -- sacc. exact E.
          -- sacc. lia.
    - arun aret_eq. apply KT; try reflexivity; try assumption. lia.
  Qed.

  Lemma arm_COMMENT_safe : arm_safe COMMENT arm_COMMENT.
  Proof.
    intros w0 s c r HW E HP. unfold arm_COMMENT.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    apply (POST_name_like w0 4096 s c r COMMENT _ HW0 E (or_intror eq_refl)).
    - intros w' HW'. cbv beta. aleave. exact HW'.
    - intros s' r' HC' HR' HCm' E' Ewb EL Eb Eh Eo Ep El Hh. cbv beta iota. arun set_mode_eq.
      apply (POST_arm HCRC arm_HCRC _ _ _ _ arm_HCRC_safe).
      + winv_split.
        * core_keep HC'. apply CORE_length; exact HC'.
        * exact HR'.
        * split; [common_keep HCm'|]. intros _. rewrite Eb. exact Hb8.
        * rewrite Eo. exact HWF.
        * rewrite Ep, Ewb. exact HWB.
      + reflexivity.
      + phi_norm E HP. lia.
  Qed.

  Lemma arm_NAME_safe : arm_safe NAME arm_NAME.
  Proof.
    intros w0 s c r HW E HP. unfold arm_NAME.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    apply (POST_name_like w0 2048 s c r NAME _ HW0 E (or_introl eq_refl)).
    - intros w' HW'. cbv beta. aleave. exact HW'.
    - intros s' r' HC' HR' HCm' E' Ewb EL Eb Eh Eo Ep El Hh. cbv beta iota. aflat. arun us_eq. arun set_mode_eq.
      apply (POST_arm COMMENT arm_COMMENT _ _ _ _ arm_COMMENT_safe).
      + winv_split.
        * core_keep HC'. lia.
        * exact HR'.
        * split; [common_keep HCm'|]. rewrite Eb. exact Hb8.
        * rewrite Eo. exact HWF.
        * rewrite Ep, Ewb. exact HWB.
      + reflexivity.
      + phi_norm E HP. lia.
  Qed.

  Lemma arm_EXTRA_safe : arm_safe EXTRA arm_EXTRA.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeA4 ()) [] "#-=$p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g001KS11g0031g004OS12g005mS13g007KS14f2f1f0O3O1g008fS15g009@S16g009^S17f!sB%;<S18O3S19g00<XS1:g00=4S1;Q14f4f3f2O3O1Q1;f5O1O2g00>QS1<Q!tO$@8S1=f6g00@XQ11Q11f0i201spB0120O2S1>!sP%B1S1?g00CMS1@Q1=Q1@g00CmS1AQ1@!tY$EFS1Bg00EdS1Cg00FAS1Dg00F_S1Ef0!sJ$H>S1Fg00H\S1GQ!s%=g00IAS1HO1O1S1IO1S1J!s2%KO1S1L!s2%MO1!s/%N!uO$IfS1OO2O1Q1?Q12!tq%JD!s1$2f0i211r!uO$1O2S1P!s>$?!uB%!s%$AQ1=O1Q1BQ1C!s7$6g00K]S1Qg00L:S1R!u<&MXS1Sf1O1O2Q!s;%Q!s6%n010!s#$2!x[%TQ!t_-=!t9'!t6%g00O8S1Uf1!s2$PUS1VQ1T!s3$R4S1WQ1=g00SOS1XO2S1Y!t'1!ss$!s|&g00SoS1ZQ!y_$UHS1[g00ViS1\f0g00XJS1]g00YaS1^!u$+@Q16Q1QQ1Rf!tq$Sf3!uH'!s6,!uH3_O2!y]&Z>S1`g00Z[S1a!sx%_O2O2!w$&1!tf%\9S1b!yY%]RS1cf0Q1]Q1^Q1S!tT4!zf$Sf4!tT'!s6,!tT1!tQ%!za&1pB!s:$4!s-'Q!vH01!vH,!t;%>!s/'!zv%!x\'!t\&!wt&W!yR%_4S1dO2S1e!s9,TS1fO2S1g!v83h!t_%S1iO4S1j!t]%S1k!th$121O4Q!s[0!th$!z7/f0!y=-b!tu$!vM$OO2S1l!ue'!xf2`4S1mg00aRS1n!w;'bmS1o!v61S1pO4S1qg00dKS1r!t@$i222okn01122!u?'!t6$2S1s!u-&0Q14f5f4f3O3S1tf5Q1tg00ehS1u!#39&!sO%!sL&5f2Q13Q1t!{0$gGS1v!xQ$7f6O1!|b%gcS1wg00h>S1xf7O1Q!s5$i\S1yf6f5O2S1z!s:%k:S1{f0f7g00lVS1|f5!s~$n4S1}f5O!vu$wg00oRS1~f0!se$3Q15!t8$10nS20!t0%O!s=-2MS21!t^%OO3pB1000S22O!s$&i231z!uK$3f3Q18f2O6Q1wQ1x!sZ%wQ1yf5f4O2!s2${Q18f6Q1|f4O1Q1}!{$$4!sA$~Q18!sP$!tJ&Q20!tE+!s8'1f5!tW0!tT'!t@&!v=%Q!v/$!ua$13jS23f7O1g015JS24Q!v%%Q1FQ1JO1S25!sf+!ug&5fS26!vY%17CS27!s=%8[S28f6O1O2O3Q!uw'g01:;S29f9!z''@!#4i,!|C-DQ1Ef8O1Q1NO2!|K&S2:!#6}'Q!#6cG!~\&!#6D%9!#6T19!#4232;!#6T=Q1Uf9O1Q1VQ2;O1Q!#65>Q1Z!tm$[Q1\!#4F+!#5t;;!#5t1;!th5<!#4I$Q1`Q!#5j%!s9$!#5j-!~90!#5`A<!#5`1<!#5`c!#4<@sQ14f8f7f6O3O5O3f0Q1x!vm%!{Y$9f8!ym&wQ23f:O1Q!z;%8O1Q!z32Q26!s=%7!s3$8!xG%!{n/:O!{\%S2=!{q,9O!{q5!tL&:f9!tL/;!tL+9!tL&S2>!tO29!tO/:!tO3;!tO+?!tO,!td,@!tR,Q29f=!{sG<O!{s0!{p`=!{p2=!z-5A!{pB!s,$VQ2AO!{pp?!{p2?!th5B!{p5B!{p^@!{p2@!{p~!{p+<f;f:!{p,yf<f;!z@/>!z@+<!{f9<!z=/=!z=3>O!#8V2=O!{c3!t;,?!t;+=!t;9=!t;/>!t;3?!t;4>!t;2Q29fA!{JG!s6$!{JjA!{J2A!y`5C!{JB!{B$VQ2CO!{JpC!{J2C!th5D!{J5D!{J^D!{J2D!{J~!{J+@f?f>!{J,!z%$A!z%+?!z%9@!z%/A!z%3BO!z%3AO!z%2!ss/A!ss/B!ss3C!ss4B!ss0Q29fE!ztGDO!ztmE!zt2E!y25E!ztBEO!zt%!s-$!ztmG!zt2G!th5F!zt5F!zt^H!zt2H!zt~!zt+DfCfB!zt,!ya'C!ya/D!ya3FO!ya3EO!ya/f9Q1yfFfE!z_&:Q1OQ1afF!uX%!s8+R!s8-!sp$!vh%!t,$!sB'!#H/&;YS2G!w\%S2HO3!sm,21!t#2g01=8S2I!t+6!sR%Q!sB+!uZ+!t#&J!t#$g01>VS2KQ1|!t[%}!sq-6!t6/@2S2L!si$GfHO1f0O3S2MO2Q24Q2MQ1FQ1MO1S2NO2O2i241ipB1124!~~$4Q2Hg01AJS2O!sQ$GQ!#ZF%2P!s6$KO1S2QO2S2R!sy&JQ2RO2!s$3Q29fJ!}qGIO!}qmJ!}q2J!|/5S!}qBJO!}q%SO!}qpL!}q2L!th5T!}q5T!}q^M!}q2M!}q~!}q+IfHfG!}q,!|s'H!|s4I!|s7!xy$!sB'!{m&G!xC%S2U!|n2I!sz12I!sz6!sM%!sB,!|i+!sz&V!sz%!|d%!tL$}!sl-!|d,Q!|_+K!|_'W!{d&WQ!|W%!|R1UQ!|,+V!|,9!v'/J!v'7!zG$!sB'!v'+K!u/%X!v'2J!v'4J!v'7J!v'%!sz08!sz'Y!v'/!tL$}!sl-!v'7L!v''Z!ub&Z!v'8X!v',Y!v'6Q29fN!#30FMO!#30lN!uO%!s6/!}F3[!#30ANO!#30$[O!#30oP!th'!s6,!th3\!#304\O!#30\Q!t@'!s6,!#30~!#30$MfLfK!#302R!#5~&!{q1!xg$R!#5$%!{q+!x1$S2]!{q2M!{q4M!{q7M!{q%!sz08!sz'^!{q/!tL$}!sl-!{q7O!{q'_!{P&_!{q8]!{q,^!{q7!uo2!yy$R!zk&!uo+O!ts%`!uo2N!uo4N!uo7N!uo%!sz08!sz'a!uo/!tL$}!sl-!uo7P!uo'b!uN&b!uo8`!uo,a!uo4Q29fR!~`GQO!~`mRO!~`1R!|v5c!~`BRO!~`%cO!~`pTO!~`1T!th5d!~`5d!~`^UO!~`1U!~`~!~`+QfPfO!#I]1!uF%PO!{]$P!{]1QO!#Ii%!{Z-Q!{Z4Q!{Z7Q!{Z%Q!{Z1!xp$S2e!{Z/!yx$}!sl-!{Z7S!{Z'f!{9&f!{Z8!u/'!z$%!{f+e!{f5!uI/R!uI4R!uI7R!uI%R!uI1S!uI%g!uI/!zd$}!sl-!uI7T!uI'h!tt&h!uI@S!uI1g!uI2Q29fV!~/GUO!~/mVO!~/1V!|E5i!~/BVO!~/%iO!~/pXO!~/1X!th5j!~/5j!~/^YO!~/1Y!~/~!~/+UfTfS!#=i121!#4}&!{7-U!{77U!{7%U!{71!xC$S2k!{7/!yK$}!sl-!{77W!{7'l!zb&l!{7@V!{71k!{73!u5/V!u57V!u5%V!u51W!u5%m!u5/!y{$}!sl-!u57X!u5'n!t`&n!u5@W!u51m!u50Q29fZ!}DGYO!}DmZ!}D2Z!{Z5o!}DBZO!}D%oO!}Dp\!}D2\!th5p!}D5p!}D^]!}D2]!}D~!}D+YfXfW!}D3I!#4:&!z{1Y!z{%Y!z{1!x1$S2q!z{/!y9$}!#3f&!z{:[!z{'r!zN&r!z{@Z!z{1q!z{1!ty2Z!ty%Z!ty1[!ty%s!ty/!yU$}!zG'!ty:\!ty't!tL&t!ty@[!ty1s!ty-Q29f^!|tG]O!|tm^!|t2^!{25u!|tB^O!|t%uO!|tp`!|t2`!th5v!|t5v!|t^a!|t2a!|t~!|t+]f\f[!#FC421f\!zg%\!zg1!~i$!zd/!x|$}!#3%&!zd:_!zd'w!z7&w!zd@^!zd1!tJ'!s=,!|i,!tS%!xr$}!yd'!tS:`!tS'x!s~&x!tS@_!tS9_!tS0Q29fb!|CGaO!|Cmb!|C2b!zY5y!|CBbO!|C%yO!|Cpd!|C2d!th5z!|C5z!|C^e!|C2e!|C~!|C+af`f_!|C+!zA%`O!zA$`!zA+!z>'1}!~8':!s2&Q1Fg01AgS2{Q!s%/!#ng$!$Il%2|O1S2}O!#eB0|!sr&24!s2&Q2OQ2P!t3+!sU+!{g7d!{g'~!{:&~!{g@c!{g9c!{g4f!{gGeO!{gmf!{g2f!y}430!{gBfO!{g$3!sh$!{gmh!{g2h!th51!{g4!s9$!{g[i!{g2i!{g~!{g+efdfc!{g%!#z<%0!{W0c!{W-cO1Q!{-6d!{--d!{-/d!{-Dg!{-&3!z>$4Q32!{-@f!{-9f!{-1!t;;h!t;'3!t;&3!t;@g!t;9!s=,!|A%j!|AGiO!|Amj!|A2j!zW54!|ABjO!|A%4O!|Apl!|A2l!th55!|A55!|A^m!|A2m!|A~!|A+ifhfg!#BG+!z%7j!z%'6!z%&6!z%@j!z%9j!z%/!sY2k!sY9!s=/9fn!zZGmO!zZmn!zZ2n!xp57!zZBnO!zZ%7O!zZpp!zZ2p!th58!zZ58!zZ^q!zZ2q!zZ~!zZ+mflfk!#@^+!yG-m!yG9n!s=,1wQ23fpO!$<C&nO!$<C$Q29fr!y`GqO!y`mr!y`2r!wv59!y`BrO!y`%9O!y`pt!y`2t!th5:!y`5:!y`^u!y`2u!y`~!y`+qfpfo!y`&^Q23!vm$!y/%q!y/&g01BLftfjO!#>O-!v@'24!s2&!#4p'1!w,$xf!ux$yfwf1O2S3;Q23!uP%5!zR$0f4O1Q20fzO1O3S3<!#R&&}!$]M&y!s?%!$T<'6f5O1Q26!sX'>!s?'!$^y$21f{!s?%!$SE'If7!#Rr$|!s?%@!u6-Rf8O!tg$A!s8$!s5$Q1Rf}O1O2O2S3BQ1<!yP%p+01B!x8'li252s!$bB$5S3CO1S3DQ1pQ14f:p+01@f9O3S3EQ1XQ14Q3Cf:O1!s?-Fg01D2!s>$!s<'4!t93mQ!$dl%Q!$dg&Q14Q1cf:!{s$S3G!sw+!t5%g01EQS3HQ3GQ1nO2S3I!tA-Jg01G1Q1nQ!s_,4g01HVQ1nQ1o!tD%!sY+g01J8g01KkS3KQ1xQ!s~&FQ1GQ2{!s+&!#Lq%G!s5$|!#Lw+!s$+2S3LO1S3M!w<$y!tG'2S3N!s8$wQ23Q!sI%OQ2>O2S3P!s?$!x]'!$X}-!sd$!wa$3S3QQ2=Q!$X_&S3RO2S3SO2S3TO2S3Ug01LFS3Vf:Q3Lf8g01MiS3Wg01NCS3Xg01NeS3YO1g01P8S3Z!$Z&$Q15Q3XQ3YO1Q3Z!th$Q!sB&3eQ3W!$Ay$Q\S3[!sW,16Q3[!sR&[!sR0!u1%g01S;S3\!sX%S3]!s]+!uP%3\!sc$O2Q3]!sa-0!t0020!t0%!s=&3eS3^!t_+T[S3_!t_1_!t_&_!u33V:S3`!sR1`!sR&`!sR3WYS3a!sR1a!sR&a!u_9Y7S3b!u_'c!u_3b!u_+c!sa5ZUS3d!sa'e!sa3d!sa+e!sa5\3S3f!sa'g!sa3f!sa+g!uS/]RS3h!uS1h!uS&!s=%3eg01_0S3iQ2PQ2QO2S3jQ24Q1OQ2PO2S3k!#D<&Q!#5\%OQ2!zH$l!zV%!z\'m!sN'!s\$ng01_XS3og01`4S3p!t,%f1O3!~G%i262HapB0126S3qQ3nQ3o!si'RO2!t'+!sF$rQ!to%1}p+01!$We$!th+!s;%BO1!to,O!sS,CO!#Q|%!t{,!t;&!tc%!sL%DO1!tj,!td%!ta1O!sR0!sx0126g01`XS3sg01a8S3t!}&$adS3uQ!s3&bDS3vQ16!s3%bS3w!s3'c@S3xg01cdS3y!s;'dOS3z!#6&$g01dnS3{g01eNS3|Q!sL&Q!sG'Q!sB$f2S3}!xd%f]S3~Q16!#6C$40g01g@S41Q40O4Q1XO7Q!sm9Q!sh$Q!sX%gS42g01hN!yM$!sv$2PO2g01i1Q1KO1O3S43!sw&O7g01iO!s{,{O2S44g01j1f0f2!zP$@Q1f!zG&@g01jcf0f2O2Q1fO3dg01kO!u'%f1O3O4S45i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9!#;=,OO2Q3lO2f0i2:7__arith!sL$:i2;6__sat9!s6$;i2<7!s6$10!s7$<i2=!s7&1!s7$=i2>!s7&2!s7$>!#>^-!#8%$4!#M1%46!#>^%eO?Q3KQ3NQ3Tf7!s1$PQ3S!s/$OQ2>g01knS47!#7c$6Q!#5@&Q1E!}f01E!}f%!s=&!~:-mSS48!sR048!sR%!s=&3eO6g01o2S49!sq$}f~O1!x6$4f0!$l&$4:!{S$3f<Q!$lA$f4O6O4!tu$QQ3RQ!sa%26!sa'!t8$f0!#:O/!$\z%!sp&j!#:r%f3O6!se'1!tH+!#@C%f!$l]%4;!|U'0123!sU'0!s|&!t?/!$VB/!sF+!$VE'!tK&i!#93%f5O!$o?&f2O6O4!s$%Q1wQ3MQ3UO2e!x3$xQ3IO1S4<!s@$!#=G${Q1nQ3IQ1|!$o~$!v6$!sb%1~Q1n!#?z+3!#la'!st$!sl37!t'&=!st=4=!#@p,!#;K'I!uQ&Q!$ot-!t5+1xg01oPS4>Q3JO1S4?O!$s1%g020jS4@!s>&Ag022DS4B!s6&CO2!ti,4?O1S4DQ4?Q1|Q4C!tj$!s-$!tk,DQ4AQ4C!tj/4!$iI3Q4BQ14Q3HQ1cf!$xs$!#Bz$4E!wm$f:O3S4FO1S4GO!$k02!uK&3!tp$!#;9&1nO2Q1;!#7|%!s8$!%$[%!s9/:Q1`!s%%g023^S4HQ1FQ1!}D$IQ1R!#8x+4HQ25!#92-!s:+2I!s:-g024;S4Jf0O1O2f!#KJ&3f|Q18f}O!tB0Q4HQ!t5+@!t54@!t56!s:+JQ18!t1$0O2Q3jQ3mQ3qQ!#;'1C!#;'6D!#;'9E!#;'GF!#;'MFO1O2S4K!#;-0p-0p-!#[l$!s%3g025YS4LQ3tg0269S4Mg026eS4N!sD%7NS4O!s1%87S4PQ16Q4I!w=$8`S4Q!sA%9IS4RQ!s%-g029hS4SO1O1S4TO1S4UO1S4VO1S4WO2S4XO3Q!t3$Q!t-$Q!t%%!#55$YQ!t#$Q4VO2S4Z!sP3!sE+UO2S4[!sE,!s<%RQ!tF$2S4\!s9'SO2S4]O3S4^O3O3O3g02:GS4_O2Q3sQ3tO1O3Q!#>6'2;3S4`!s`$`!uW%;QS4aQ16f4O2S4bf2!s@%Q!s;%6O2f7Q!#>h%O4O4f1!sF0!uK$cf3!s;07!s[3O4Q!#?F'2;oS4d!#>+8x!#?282<SS4e!sB7f9O6!#>z?g02=7S4f!y&$HO2S4gQ41Q!s7&!#Mm&!$c@%4h!v{%i!#?',2=ZS4j!#XD$!u,;!#@J?!t8$!#tc&2S4kg02><S4l!sA,!tF'm!#AD&!t?e!uK'2S4nQ!t:+4hO2S4o!t5Kx!tLV0!v}$!t1'S4pQ!x$::O6!u`ag02>cS4q!tE$!s+,g02?FS4rQ!#DT'4IO2S4sQ4iO3Q!s?/!}I%tQ4oO3!sA+4tQ4m!s6$!#F2%F!#yi+S4uO2S4vO3!y[-!t+$w!vr3!vDA!u'3!tJ'sQ4g!tX0n!th2k!s6%!tP'!tE'O8!s$'Q44Q45!#Ew$!#Ek$!#Eb$i2?4__x1pB012?i2@4__x!#9G$@i2A4__x!#Ag$Ai2B4__x!#]Y$Bi2C4__x5!s4$Ci2D4__x6!s4$Di2E4__x7!s4$Ei2F4__p!t0%Fi2G4__p!t0%G!#7N=Q1wf7Q1:f0f!$yY%5Q16f3f7!#=j&f3f6!$O5,f7O2!%&`$!#;D2f9!#;$&f8!#;4+f:!s2%uO2f7!s]85!sQ+6!s]-7!s],8!#:i0!s+812?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf!$<]$!#:~&Q2}O2S4x!#<P&R!%-n%!#=D$!$s_$!s0+!#</'6Q2I!%&k$}!s,%!s]$f7f8f;fQf5O>!#K,$!#J{$!#Jp$!#Je$!#JZ$i2H2HP!s2$H!#?77!#II%!#?4&!s5%!#?1,!s7'S4yQ4JQ1n!#?1&e!su&!s>&7Q4E!#]7$!sC/!t:1Q4G!t;0!s6&!t<-!s8-!sz%>Q4F!#^8&!t#,;!s<$!s6$i2I3PW!#Mb$IO:Q29p!#`|$=Q1oQ3J!#K`$!s>1!#i2'!#aH53FO5!sX$i2J2H!%H~$Ji2K2E!%H+$Ki2L2Ep!s2$Li2M2Eo!s2$Mi2N2Eb!s2$Ni2O3Ew!s3%Oi2P4HCm'!s4$Pi2Q3HR!s3%Qi2R3HC!s3%Ri2S2r!s2%Si2T2s!s2%T!#fz0!#fq+3<Q3=Q3>Q3?Q3@Q3B!uZ8!#du$3E!$$3+!s+V12S!s+$T!#nq/vO!#nq1@!#S~$f0O2S4z!#T$$!sX0w!sX1f0O3!sI$!sO4y!sO629f{!uQ'!#pX1f!#p>`{!zT$!s60!#nT14{!#p>A{O1Q1VQ4!s-$!#p>l}!th'!s6,!th3|!#p>3!s9$!#p>Z~!t@'!s6,!#p>~!#p>$zfyfx!#p>$i2U2Cf!z+$Uf1!y16x!y11S4}Q1fO3Q49g02?iS4~!w[&!y#%=!y#-@!wP-!y0Iz!y02z!wF45!$5yBz!y0%50!y0q|!y02|!th51!y0451!y0^}!y02}!y0gS52Q1sO4i2V1x!sa$VS53Q14fyfxfwO3S54O5Q!xC'!~b&f0O3i2W1!#fP$WQ1<!xZ%fzQ1PQ53Q54fwQ54g02AF!sA$2!%W#%1!s~&5!uX0w!uH%y!uX'!s6,!vr35!#EZ$BeQ1R!zI%!y;&g02CGS56Q24!sA3Q1:!s2&!s@&O2!tF&!sL/O3!s;&yO!#43&O2S57Q1@Q!s}+z!xk0:!s2&!s@&O!$Ah1@!#^8%R!sJ%!~&6S58!sn%58!sM&!#C&$!s7%!~k&O2f!#z[$R!#5<$!xx'!#VI6!sX%S59!#VI2!#@z%!#VI3!#X[%!#9f-S5:!#VL5B!#VL4S5;!#VO;B!s~2!sU$<!#Ej%!#S@%!#S>&!#R</2O2S5=f1!#R?+S5>!#R>&!#NqXgQ42Q4n!#MK&5?!#Oh`!#NB$g!su+@!#K\+x!#OPN5@!u-E!t70AO7S5B!s[H!uc,C!#L,$!#L#:!x8$?!s+$!}F%!#gU$f!y\$D!#J1%!s3$E!{C/!wm%FQ1:f2!s2%G!zv$f2f3O2S5H!#II3!#I7'f0Q1S!#]t%!#HA%BO1f5fdO4!#GrBX1H!ty$X!#5z$:!{s&!|%&!{z259Q5:Q5;Q5<!#M4+!z93!yrE5C!#TxY5@!#TK:4O6S5I!#R,-!yOS5CO7Q5A!xJM!s+$F!#P4,:!xS%Q1wQ5E!w{%J!xP&5FQ5HO2Q5G!x4=!#N#$!$6e$!x=,!$6I$!xB'!s?,f5f>O5!xLA!xG,i2Y1bn200212Y!#6+%11000!s'$i2Z2b!#K6$Z!s+$Y!zW00O2S5K!uV$!#8<'!zY%0!#89+2!#?X$!#nU$2O1S5LQ1@Q!#GZ0f!#@q'5M!#GP5f!$E?$S5N!#GF$g02CkS5O!w#'wQ1!#;~+!#?y+f2!#@79!#74%Q1V!%hK$!#@91S5P!sY$!#@<Df!$=b3f!$=aJf9!#?&@S5Q!#?,54!u1$p+01@f~O3S5RO1g02DES5S!t;$X!$1^$g02EbS5T!sU$!wo%U!tJ%!ur&f6O2S5VO2!sr$!uS&~!uP&~!sF%!uN+!s6+S5W!#er$Q23Q5UO1S5XO2i2[2ck!u?$[O2i2\3Ccp!zt$\!#FU0f3!xU+Y!#FH$1U!#tn$!y#/U!#<3%!xw2U!#4m&0O3Q!xjHVf!$=%8!vc$Dp+01C!sz%3S5ZO1Q!va/!vY%D!vY%[!sR/!uu+[!x,+[!}s$12J!ue,!yz,f!zn$GCS5\!u&9Vf8!tb&!t1%!s`%3S5]O2!tb6C!tb%^!sR/O3S5_!te&^O1S5`!th'g02G]Q48Q4>!t3&!sZ%p!w&$3S5aO1!yY$I>Q16Q2GQ4@Q!s;%Q1aQ4B!s3&f7O4O2S5bQ3K!u427Q5a!tx8BQ5bO2S5c!t@/O3S5d!ty&cO1Q3W!sr+5dO2g02JX!tu+BQ5cf>f0!#}X'p!#@~&S5!$4Y+!s;-fQ5eO8O4!#NF%J!wU5dO3Q!wP;W!u8&5]O3Q!vo$!vg,Q48!t6&!ux3!s\+aO3!u|8!s`+O2S5g!wE1h!v0%i!v-$gO1Q11Q1xf0O1Q23!$@P$!#xo%!#Ll$OO3S5j!s;'1p!#=s&!%[G+19!#[~%14f!x_$Fp+01E!&-t%p+0!#jm$Q13Q14f5p+01G!sM$!sH%!$B>,6!#FG'!s2$!$&^%S5k!$BA2p+01Lf!sS$!$BA8<O1O3S5l!s?&!$BA'p+01NO1!#{:+!$BA&p+01O!s?/!$BA&p+01P!s?/!$BA&p+01Q!s?%wQ!$B21p+01R!#:+%!#\#$V!#8//!$Av0Tf9!$]?-!s+V!#\2,!z=$2:!~e$S5mQ!#NI,p+01JO1Q!%x3,!s91!#4f26!#>s&!#<b'p+01K!#<e1!$:#$5nO!$2-%Q5L!tL&o!{t+!%qN$d!vd&0Q14f=!w9$!wW%3!z|%f=Q4!%kn%!sC/!v7$12J!#80$i2]3H!#8=%]i2^2c!$2a$^!#W~$i2_4TAIL!s4$_i2`3HL!vA%`i2a3HW!s3%a!s+$Hi2b1!#h#$bi2c3HW!#hF$ci2d3HCm!s3$di2e2H!#hY$ep!|o$16!s%Gg02L>S5p!$BB'!sE4MRS5qQ5q!sh95p!s%&!s8+3YQ1xg0!{{$rfSfR!%=8$fN!%Hz$fJ!%U4$fFfE!%`1$fA!%h/$f=!%p[$f9!%yU$!&+Y$!&:C%TO1S5s!~o$rfT!s}i!s{%t!}O+Q5r!%4'$!t'eOT!#4F'u!#4F-2K!#4F1!~Y%7Q5rfV!tKi!tI%8O3S5v!#5K'Q5rfW!t0iOTS5wp+02Mp+02L!#6A+2O!#6A+Q5rfX!t@iOTS5xp+02N!tC$!#772Q5r!%-b$!t:e!x~%y!#8,$5y!#8%'z!#8%52S!#8%=Q5rf_f^!$~T$fZ!tn_OTS5!$SG$5|!#8w52U!#8w92V!#8w92W!#8w92X!#8w<2Y!#8w-2]!#8w<2[!#8ws!#f{,Q5r!voc!x_'!|5%!#n|-fO3S5}!#:'12QO1!y|&\!tIi!y|%~!#:y&!t/$5~!#:uG2R!#:u0Q5r!yzgf;f:OTO1O2S60O2Q!#;Z,Q5{O1S6!#;^%3W!#;^$Q5TQ5rf`!{KiOTS62Q48Q6!#Ob$+02V!{A%3!#E>%J!s+$\!s+$]!#<7&012U!s+$_!s+$`!s+$!#g7$!#ZC$!#v}$c!s+$d!s+$ei2f;is_self_bl!#N\$fi2g6is_wa!&KW$gi2h7is_ba!#N}%hi2i7is_sane!s7$ii2j8is_code!sZ%ji2k7is_wor!sZ%ki2l7is_len!sH%li2m7is_next!s7$mi2n7is_hav!s|%ni2o8is_ndis!sI%oi2p!sZ$len!s7$pi2q!sI$cod!s[%qi2r;is_distbit!t:%ri2s:!tK%!s:+si2t!sO'!sd+ti2u!sO&!s:+ui2v8is_extr!vl%vi2w9is_offse!th%wi2x9!s_%gt!#{j$xi2y!vU$!t@'yi2z!uW$ol!wD%zi2{=is_window!wF+{i2|9!s=+!s9$|i2}8is_w!vL+}i2~!s8$!vM+~i30!s8$siz!s8$30i31!s8$!tQ'31i32!tQ$ea!tQ$32i338is_total!s8$3i34!x:$he!x]%34i357is_dmax!s7$5i368is_flag!s~%6i37;!x&&dic!tq$37i38!xr$rap!s7$8i39!xr$a!x>%39i3:7is_m!w2&3:!#AUln011240101T113:13913813713613513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12ffwf>fjf}f|f{!tn$8f6f3f0O!$g`$0Q5aQ5h!#3B%=Q1XO2S6!#9u$!#Ox$XO3S64Q3Wp-1Q1=O2S65Q15!s4%Q1=O3S66Q66Q64!#Hf'p!#N]'p!#O+$!#Pg+G!#Pg%G!#Ho&!#OO'3g02PXS67!#Sa+!#QM+p+01H!s},O3S68O3S69Q69!#Qu5H!t4&H!t4'!s],:!t7$Q6S6;Q10!t:'i3;1wpB113;S6<!tP+6<f!uF'I!tQ,O3S6!sZ$<1f!y>$<!tQ+O2S6>Q6>Q3WQ6<Q6>O2S6?O6Q!t<0Q6>Q68Q6:f0O6O6i3=2H1!sp$=i3>2H0!s2$!#cx,pB2!s0:Q5ieQ4!$L8$Q5gf>Q5f!#GW,gO1!#Vj,3eQ5e!#@4&E!#Ti%E!sD-!#WC$!#UQ,!sS&48!sS%!s@,3e!$Re$!tr$J!{D$Y!#a$%1!tl+J!#eV%!#^7C!#^~+Q1V!&L4$!#ce26@!wO&@f~f}O3S6A!#^<7!$-\$6B!sL%!#^6&6BO1S6C!#^9+!tb;5PQ5R!t#3!tk%f~!sv&5X!#YV'!uP;!#f@;B!uY%!$}W6S6D!#C>/!#f@=9!#f@39!#f@J:!#f@>S6EQ5aO5!uu01c!#[[&!vy%F!#ej+BO1!$<W$p+01A!tz%!vJ$!tz%!xB&!$<z%!t{$!s90!wf-FO!#bv,f0!yCFC!vh%8!vh8GQ5]O1!#^M+!ssCD!ss%!#eQ7!#e=;1O2S6!~q$!#e=26HO1!y2UF!tS%!&Qh6S6I!y2K=!y24=!y2K>!y2/S6J!y53!}8&!#7Y$!vU%3S6K!yF;F!yF%L!yF,FO1f;O2S6M!yI%E!yI,D!yI,D!sL%!yI/!s9+!w&-L!yI3!w&,6IQ6K!w|8Ff3!tI&!u6&!su'!#:=%f4O2O1!#eC;!x&<I!x&%>O!$2c[f@!x#4@!x#KA!x#1N!x#46=!wk;I!wk%O!wk,I!xx%S6P!vH%H!wk,G!wk,G!yF&!wk-!s9&S6QO2S6R!wq-O!wq,f5!#hY2!vr<H!vr%=!{v8S!vuK?!vu4?!vuK@!#6&>Q68!vr;Hf5O2S6T!vr,H!}=%S6U!#?v%!vr,F!vr,F!sL'V!vu/!s<+WO2S6XO3O3S6YO3S6Z!v{$TO1Q49!#Al6Q6!{;%p!#A3&[O3!w>,!wI,!s-$!s4'f0!s61!vz?A!vz4A!vz,f0O2!vy<C!vy/f0O2g02QSS6\!$8L$2S6]g02S0Q1=!&u[$S6^i3?2w'i3@2rcn10112V00032012W13?1013?2013@13?Q6]Q6^!sLD!{y:6O2S6_Q!{h,!{4%S6`!$nV%W!w8B!xM0]Q6VO1S6aO2Q6WO2O3S6b!wPI1bQ6N!vg$!uFI!to116Q6VQ16!#@o/!t{&g02TMS6c!u'$_p!~F2!tA%Q!$:T$cQ6_!u<$PO1!#7&$!t6,!$ps&6U!t6:Q!t116R!sx'f0!sr5!#sN3!#s<1JO!#s<@Lp+01K!#s<,!&-S%!#s<+M!sM$!sH$!#rq8R!#an-!#r[8T!#r[:U!#r[:V!#r[:W!#r[=XO!#r[-\!#5F/!#r[0Z!#`bm!#rM4PO!#rM3!s9,!#rMH!&'Z$2Q5n!#]U'!{c+!$Gs/<!#8A$2O!$%97f<!wE$p+01S!x1%!#=v/f<fB!}g%!sI+!#=s'f=!#3y$!za>5Tf>fDO2S6d!wz$!{u,U!#7I+UO1f4!#;=0!s9+S6e!{C&d!#5@%>!sA,f!{R$!#31/f!t5%6e!tw%i3A3HCkpB113Ai3B3CRC!s3$!#sV$\!s+$]!#tV-!s+$_!s+$`p!#t@,!s+$b!s+$c!s+$dp!#t#'H!#@g&!s%C!#sz;Q!#suR5sQ5tQ!#pw1Q!~%1!#or/wp+02S!#e#$!#n}+U!~&,Q!#n0$T!sN$!xx%!#ls7Y!~'0!#kg7[!#kg:\!#kg:]!#kg:^!#kg=_!~'/2c!~'=2a!~'o!#jM3WO1Q!#iS,!s5%!#iSH!#4>&!#hR,!}{66!}w?Q5{!w:$p+02Z!}x6!sF%1J!#h4$!sM+!}|+Q6!~=$K!~$$!$0S-!#=]2Q5r!%hM$!#iwdOTS6gp+01LO2!~5%Q6g!~6'!x~$!#3/'2\!#3/'2\!#3/3!s9,!uI$2pB013A!s+$BpB!#j_h!s+$f!s+$g!s+$!#f{$i!s+$j!s+$!#fT$!$cs$m!s+$!#i3$!$cm$!$d#$q!s+$!'5>$!#gT$!#fe$u!s+$v!s+$!#g1$!$U&$y!s+$!'%d${!s+$|!s+$}!s+$~pB013!#]k$!#]}$!ur%3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9p!#e_~!#e_~!#e_2}fDfpp!$<s0!u'$>f<f9!tk$=Q1]Q6UO1g02UjS6hQ6U!$8T&!#=&0FO1!#Jx+!#=,'!s<0!#MG2iO!$qS&=Q6iO3S6jeS6kQ6j!%+c;IO1O2S6l!$UC2!&Uo%!$UC3!$1L%!#4=-S6m!$UC5L!$UC56n!$UC;L!tV%oO!$UF06p!$tG$!$tJ/4LQ3tQ4M!%&Y&X!%&b0TO2S6qQ4]O3S6rO3Q!%&I8!$V1%5=f1!$V6%3O2S6sO4S6t!$O8Ag02WD!s?4g02Wh!s<7XLS6u!$S{76u!$S{&!$~C$!%Ae&O6g02Xl!sW7O5O6S6v!$~ZZ!$~q\!$Ug'6w!$QL:!ti$xO7S6y!syBn!$W?06z!%$|[!tY:6O6S6!$ZuH!%E%&S6|!%&R~4k!t6+}!u+;7O6S6~O7S70!$U0C!t@Dg02YPS71!ua'nO3S72!tS'73!siA72!v;0O7S74!%$P$S75!$V0MA!s+$F!s+$Gi3C4__p!#8e$C!~:65o!#@#&F!';~$:f2f1O2S76O2Q1wf6Q24f!%lD-!$Tb$5O2S77!'3~'!#4x$^f4!s?%8!#4z$78!s^&!#B8?!$~d4!$~L%pB113Cf!$~R,LO!$~R%79!$4|'p!#QJ&S7:Q1:fC!#7`%!#58$7;!#5v,C!sU,f?fBfHfWO!$X'$!$]W<3D6heq_!$?t$3DO2O6Q6aQ6hQ6VQ!#8:46lQ6mQ6nQ!#6H&Q!#IE1!#6K2!%9~'RQ4W!$}K$!sA'Z!s/&6qQ!%:&&!#6Z@!s+%!$e\%!%9n+bf5!%9g7!sO'!%9b'c!sO1!%9[+!}S;!#5mr6wQ6zO7Q6~!%7Zbm!|[0!ttZ!#3><8!%6jb!%4T&i!%4N%lQ!%:Ki!#5Q$i!sr3!#3R&!%5&@!#3S9!#Gr$C!#3_-!{C9!#3T,Q76O2f!%S;$f6!%qh'77!'>l$!#PD$`f7f4O2f8O3!#3^%!#3W26f7O2S7<!#3W%<!#3WD!#3cB!%3I-!%3=+79!#3B%!#3V-=!%t='p+01M!s;%>!#WJ%L!#RN&!#3a&!#3|&f?fBfNfWfjfrO=!#3e@!#3[,!#Y<96bQ1cQ6T!#fj'Q6T!#tA+!#`|$YO3e!sfA4>Q6bO1S7?!sn,7?!snC1bQ6JQ6bO2!sB$S7@eQ7@e!#i5>>!#i53>O!#i5'S7AQ6[O2g02Z3Q7A!#jk04O6Q6SQ68O1f1O6Q6Zef0!$%G&!#O<&f1f0O2n20!#HY$1012!#Hb%!t1$X!s+$[!sL7!#fc$!w7$!#P&%!zD$@Q5Y!$ZlH6A!#\\11cQ6B!#nO+@O1!%<_$f~!v:&}!v7&}!s@'!v5&!s6+O3O3S7BO3Q!$&#+Q48f~O1g02[R!$i#%g02\4S7C!#K3%!s;$3Q5NO2Q1Cf5!$iK$7DQ1@Q!sK+6Q!%Tr'@Q1B!#Z`$d!#YC$!uT75ZO3S7E!#l,8D!$,}%D!{i%!$$=,D!$%_'+01C!#`n+B!#`n+B!sI'!#`n+!s9+!#W0+7FO1S7!$n}$!$fo+6f7!$Oz$7H!uA+Q1f!uB'!%^5%O!w|>!#|N$!#z9$!tr$O3S7IO3S7J!ub9E!ub&E!ub%K!ub,E!%;F$!ub%D!ub,C!ub,C!sI'!ub,!s9+!ub-KO1S7L!x`&^!u='!$qJ'!uD4!tz57Kf0!tWB!$Ht$!tX1!yA&M!t\+!tT+!vk+!wz'!tTI!v9,O2S7N!t_3f0O2Q!t=@a!t=K!t'5!ua,!%@7$!t25!#{]0!{D57F!w<,!{%7!v&'O2!tw,O2O3S7O!}q%PQ7G!#pqC!';#&!#:5$!#pq4!$:a&O!#pq&!'+&%!#pq+!$;0$!#pq=N!#pqDP!#pq:Q!#pq:R!#pq:S!#pq=TO!#pq-X!w5$!#pq8V!#pq~!#=5$!#pq0!s9,!#pqHMO!#pq,4;!v$$!#pB+Pp+0!#6a$!#3C%f<Q48!'[b&!'[k%!sO$!yi,O!t$&O!yi-!s2$O3O3i3E2C!uM$3!$cB$!#nWcDQ16!s%H!#nW~+02MO!#nWAOp+02N!#nW,QO!#nW2P!sN$!#nW=U!#nWDW!#nW:X!#nW:Y!#nW:Z!#nW=[!{i/2_!{i=2]!#nW~2S!#nW0S!#nWM!}|'60!{a&2!w+&Xf0!#c-%}!wB$25!#ID'26f2O!&-g/!vD$!'Ib-Q5rfcfb!#m^f!$gU'!w},4!#6f1!$fG,d!tEiOTp+02\f4!zi-^!zi/r!&Po$!t:e!t8%]f5!t8%!#L}$a!$vI%!s5&Rf7!s5%!{P%`Q1a!&7c&8!s?$!#L+,2`!wQ'!#g1$1!#5p&!s5%I!%z10`Q21!'fG$I!'j}%!xD/c!sq'!#Nf'}!#5M&:!s2&!&S>6!'df$24!s2&!&S>+!'_h$!sU$!~55i!$g[Asfr!&=R$fn!&D<$fj!&Kx$ff!wROO!$,X-!&<i+D!#386fE!#356fF!#326fG!#3/9!'H$$!#3+&33!#3+<31!$gFn!%HQ,?O!$e~&!v[b!{/'OTO1S7QO2!t+'7Q!#3uDf!%v4&!$ex,p!t`iO!#4u&!#=S,Q5r!yHifOOTS7Rp+02jfB!#>F,Q7RQ48Q7!'1m%S!s0&!sO$!#P#%BQ1Rf!#E-&!'_C&!xN$!#>:6_i3F3RHO!sE$Fi3G2RB!s2$Gi3H3RPL!s3$Hi3I2R!s2%Ii3J2RP!s2$Ji3K3RNH!s3$Ki3L2R!s2%Li3M2RN!s2$Mp!#?92ci3N3HWF!sE$Ni3O3Hb8!s3$Oi3P2HR!s2$Pp+02!$:n$!s%;!}|%g02\WS7S!#y659!#9G&Q7S!$yh59!#9\2Q7S!$y45!&AZ12kO!#9q4t!#34h!#9q4Q7S!$xD59S7T!#:1<u!t]i!#8w$mQ7T!#:2,oO!#:2/v!t;i!t9%nQ7S!$yi59!#:G/Q7S!$x{5!#9i-1RQ7S!$#B4!sJ'!#:q+Q7S!$t959S7UO1!sl$!'3~/Gp+031O!#;20Q7S!$s[5!#;G0Q7S!$rA5!t\2!sq%!$%O3O9S7!'3L$Q7!'3M0p+034O!#;u3Q7S!$zV59O1S7W!tb%7W!#<15Q7S!$rj59S7XO1S7Y!#dR%Y!#<H'Q7!$3#%!#<I73:!#<I@p!#Y-0p+!%=J/f~!$i8%z!%Z}$!y{O!#<[8Q7S!#AB4!wH$!#<p3Q7S!#Ao4!sQ1!#=,&Q7S!#BD4!sQ1!#=B&Q7S!#Bq4!sQ'!#=W3Q7S!#CI4!yG%!#=l'D!#=l=B!#=lxQ7S!$184!yq%Z!#<L$!x2i!#3/&!#>2$[O2Q7ZQ7[!#>-DQ7S!#ID5!vV'!#>C+!z-n!tz%!#>L-!$},'!$:9&!{Nxf`OTS7\Q48Q7!':Z%S!s0&p+03;!#>L$Q7S!#Iv59S7]!vL$!',v%a!s0&!$:E'EpB!$:91_!s>$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s\$!$:]-c!s>$N!s+$O!s+$Pi3Q6ir_r!$ze$3Qi3R6ir_ou!s6%Ri3S5ir_in!s5$Si3T7ir!$zq'3Ti3U7ir!$zq'3Ui3V7ir_lef!sh%Vi3W6ir_p!sx&Wi3X!sX$!$zU%3Xi3Y7ir!$~F'3Y!#?'6!$9;+9113Y13X13W13V13U13T13S13R13Qp+02Jp!$KV%2Bf9f7f6p+02=p+0!#T_$5p+0!#^?$mp+01ip+01bp+01af4!t:$!#nI$!wF5!$>Y~!$>Y~!$>Y~!$>Y~!$>Y~yf@fl!~_,>f=f:f8f1O!#Jh&5ZQ7OO3Q63Q64Q65Q!$|a16=!#ml/I!#ml%!'nb%!$fT&!$fM6Rp!$|{&!$fC+!#J>$Q!$|x<!{:$!#gM&S7^O3S7_Q7_!#oJ8J!t\&J!t\-J!t\'I!t\,H!t\&H!t\-!#Qn$3S7`O3Q6;Q!$}28K!tc,O3O!y^%<Q!$|w$!$|l87^Q7`!$|l$!sT$=!s+$!$|`H7P!$|`&DQ7Ff@!%TA/!+16%!#I~&7FO1!s@-!$|Q'!$n=&!#Cw,E!sS%!s@,!$|~1!sS/48!sS%!s@,!$|~$!#uK/!#wt&^5!#mf,1O6!#v'/!sK+VS7a!#nB,!sN'!#s,+OO2Q7a!#o%,1O6f9f1!v`%!$L'$3!+ZA%2_7Q7HO!%^F-dO!#xa&v!s90@Q1@p-0f0Q3og02_PS7b!%#5,000i3Z1!#7C$Zg02_mQ1df0O6Q7bg02`IQ!#s>F!#vT-:O2S7c!#vWB!&9,$!#vW/!s9$S7d!#rY,f0O!&Y{$X!u{3i3[1nn10212Y12101021113Z1113[f2!yd&Yi3\2r!#~g$\!%&+%\!uu&1!%&+1\!sX%!%&+E5M!$pd9!%xw$!$TM:!$p^H4!$&S3!$Rh$B!$p^D5!$p^>!&#$74!#AD$!$V%3!#oj$|f0O2S7e!t1&|O1f2O2O2f{!u1&z!u-&z!s@'!u+&!s6+!#{m,eO!$yE,!w'GY!w';}!w'%3!w'^!'1A3f!'1@Jf6!w'RS7fQ14!#EN$O3S7g!w18}!w1%h!t7&}O1f3!w1$|!u7&{!u4&{!s@'!u2&!s6+!w1-h!w1,Q29f~!v4'!&1607fQ1kO4Q1sQ7g!'2/0!$ge8BQ7DO!$yG,6@!w5K7!w547!w5K8!{:S6AO1Q!$0U'!uE@1C!$0$$2O1Q!%p$6!%3p3!#<b'A!$G=$iQ!%oT+!%o+-7iO1!#{{%C!wC9!tW4!'2y46DQ6EO!&1n9Q1sQ5a!w|'!uW>8!s~5G!w}K!'+93f!'+8Jf;!w}S!%2n$!w27Cf3O2!#9Y+C!%uf'!$']$!#9V&A!#9V+A!sI'!#9V+!s9+O!%,h1D!%,h%!$yf,!#3}7!vk$:Q!&9b?!#;H%Q1Vf:O!#4K\!+]73f!+]6J!$=X&!#4KMj!td'!z^%jQ!+g{'VS7kQ7I!&8L/p!#FT$=f0!$yJ%WS7l!''n/FQ7jQ!s_$!$6J3f5O2Q7cO2S7m!wA$Q7dO3S7nf!wE4!u[%!+lu$!tj+h!tj0oQ7nO5Q!tM&1!tM+1>Q!sB$Q7mQ7nQ!+iw2Q!tJ-5!%Xj&SQ7mO!$5z%1S7pQ!&#33Q1S!u@,Ff6O2Q6M!xy%!&Gq<!sY-Hf8O2S7qQ6UO2S7rO1S7s!sb/!vz%!+BI:f1Q1e!&CD0!yg$s!#K^0f9O2Q6PO2S7tp!$~N'S7uO5O3i3]4ClenpB113]!&Cb2!tz-G!&Tw$!}#'G!z?'!v@-v!%|X%<!tx%!tK$!tp$!t_$7r!y>%6XO3S7wQ1dQ7wg02`hS7x!sX$dQ7w!$=I$!#JS'\Q1=Q7wO2S7y!z02J!z00!$8{&8!#:L&xQ7tO!&oz%!ul+!&ob%f0Q7tQ1|!u?&!$5U%G!&o]+f0!vG,!#Jv'p!%9$&!&t42HO!#lq-!v3$2!$9W/xQ!xJ%z!t],!u~$2S7{!#^|%23!sJ&|!#p8$p!$8d%25O2S7}O2S7~!#:U%!#p1$6XO1S8!&w'0!+Js$81O3S82!u-0H!u-7!&qA0S83O2S84O2S85O2Q3V!uz%7rf}Q3W!'2N,p!#P>+!'2e/7r!sE0!#Ma'3[!sX0!s8$!sS&[!sS4!'2J&!sY+S86!s^+!sC'!sd$O2Q86!'2g-!sY-7!ut+!vu%88!sF-3eS89!tj'_!tj4_!tj&_!u?5`!sS4`!sS&`!sS5a!sS4a!sS&a!ul;b!u9-:!ul3b!ul+:!s_4d!s_-;!s_3d!s_+;!s_4f!s_-<!s_3f!s_+<!uN-h!uN4h!uN&h!uN-!$^7E!$mY?ZQ!$m@>!$l~,75!$d#XpB!$cw91wQ5JQ1:!$P1$S8=O2Q1wf5Q24f!&$%$S8!+nm&:Q1Of!|A$?!#5v$!$W?,3!s?%@!#qk$8@!$W?>!$cjF79Q7:Q!$c5;!$c3$!'-O$!$VLA!tu,7s!#sY%s!'-2+S8AQ3KQ7{Q8!%C}$!sP$6W!uU/6VO2S8B!#4@+1`Q6W!s=$!$X`/!#4@%CO3S8!tE-!$Ft'O2S8E!s>-I!s>-F!t+0!$GO+!sK-Q!#5B$G!#6C%!wD,}!sn-HQ4xO2S8I!sF-|!sF-J!$3x$!t,'4KO2S8!s'$LO2S8!'Br$6!ts-L!uV,!+Yz&8N!xT&N!'W}/S8OQ!'WM$8C!yP&P!s4$!y^'QO2S8!s0$SO2S8TO2S8UO2S8!v~$WO2S8XO2!|[d[Q4^!|[H!$d+QyQ6{!$bmD!$pH,!&Gu:!&ME,!$cBE!$dG$!$pN%8YO!&qG-!~kw!,+^'!~M$3O2S8Zf6O2Q5F!yg'`!~M%!~=b=!~=4!$b#&fBfWfr!~=J3KQ8BQ8X!$n<M!&LqT!&KeQI!$k~%x!$hA-3!&KnOB!$g}4wQ1wf2Q8=O2!#Ow$!#6{&1f2O2S8[!wW-!&Km1!wE%f0Q7=!xG&CO2!$e|/B!&KdD213DS8\!w8$DQ8W!w8D!yp-!}`6g02bI!s-%c2!s-&S!'#<%Q4\O3Q4]!}~4S8]!$rD74bf2!&Y#,8^!'+v+cf3!$q}-!xYZ4p!$q=e!~&+k!$oK%!&}mV8YQ!$|C%k!&}V'l!&}A0!$o7_!&|65wQ8?f!$9k+1`f1f3O2!,8?,1`Q1`!&XJ%8_!${B$!#`M$!$+A4!$nEC!$n?%!${&'7>!zg-!#3--WfjO8p!#3+JEQ8!$zBAQ!~{6!%0k$1O2S8`!&XxC!#8%+5@!wMCS8aQ16Q5KQ5E!v:/S8bf0!#>A%LO1ffO2!uYLFQ8U!uYB8aQ!t/%I!t/'b!t/NGQ8T!~VQ!}g4!}R$6s!}@\!#;{F!|f+!#=IF!sw@8Y!|l$!%/c'8c!su+8c!|z\!|t5wQ8Z!#<i$!|q,2O2f3!|q+8_f4!|ZN!|T4!#SC-!$wc$8d!xt,!z/-Wf^O7!y$LMQ8S!s/$IQ8L!s/$HQ4x!y:H!|y3!|oE!&bGS3!%$$/!}KE!wd%S8e!wg'wQ5Kf1O2!}[2!w%%S8f!w+2fWO3!vYH!#46S!v;F!%8{Et!#9gPgQ41!':'&}O!%6{&!vcC!sa$:Q1:f!$XH$!vW/f0!vK-I!#4$H!'Sf$8JQ8K!#53BeQ!wY$!#LS'LO1Q6oO2!s5,fV!whg!#D{u5IQ5?!zk/?!&iOYwf2Q5DO2Q24!#3K$!#DD:f0!#P1/!'d?$6o!vJ04!wgI!wi&OQ8Rf!~d%PQ8Q!{Lw6|!v@+6|!#<RDg!zz$4f0!%0B$8>!#<Y0hf0Q7>fN!#;II!z<BgQ!sw$8dfM!{@K!s$3!#Tf,a!#c~%i!#Yb/R!s<&jO2S8k!#V5/8iQ8jO2Q8C!$Mv-21!sX&l!sn/2I!s<&m!s<&!sk+lQ!s:$8!$I^%!#Vi0!s[&n!#KE$8n!$NU6!sI%o!#U{%o!$N>%8n!#gS&Q8S!s1'!s$%eQ7{eS8pQ3KQ7~Q8!yb$7|Q7}Q47Q7qQ7rf3Q!#cn'88Q20Q7q!$4]4!#`7-1E!#`7$1E!sQ1!%5j$!sI$48!sI%48!sI'O6S8qfC!{4&2Q83fqfp!wb/!#iN$!#iA%{Q18Q7r!#YG,!#Z'+!'^>'!#h|$Q6XO3Q83!uj,!'Z<$H!'xS$D!,Yq$!t+37!#fP%rQ7rQ8oQ8n!s~+8!#my,!v7,!$Y~06R!#kt7!'`Y&4>Q7wO1S8s!#mS&Q4@!s9&tQ4B!s1&u!xN&!t^$8sO1S8vQ8sQ1|Q8u!uj$!s-$!th,vQ8tQ8u!#me,!s]$!tk24BQ7u!&iH$!']y87wO1e!#og%IQ1=Q7yO3eQ1rQ!#p6%g02d1!s3'O6!sQ/!#z4-dQ1q!s\%O1!,a<0!t1$O3eO:pB013]!tk$@Q7v!$8W%!#r;0gQ1sQ7wQ1fQ7wQ!#q~%fQ7wO3fAQ7rQ6XQ8AQ8pQ8qQ!#k;'!#`,,!wm'n!s;-!#hr+6!sN40!s;-!sN,1!sN4l!s;-!sN,I!sN4m!s;-3e!#Y0%1:Q6V!#Mv%!#bF%\!#YB~!#YBQ6wQ5I!#YB2!%O`C!%TK,!#YlfQ5E!#H[%!#5M$[f1!#YbH7;!#Y[V!|X%8k!t:$j!wb/O2S8weQ8weO;!{U;f!{U<S8x!{X3!$=`83!$O-$Y!t1&F!t1$!+7e57p!#}':7n!'KK%!$&81!s?$S8yg02eTS8!%$I$!sE%>Q1i!sH&7!~'+!tI$8y!sq3!$7$'j!$7$+IO5Q8z!tp'=!sB%!s@&7!$Gl%Ai3^4STEP!s4$^!%@g&1!u6%!%A5B1!sL,!%A5,^!vJ$!$RX%Q29fz!vM1!$4_:Q55!$/s@!'<6$VQ5!&D]6!t%-!'BWE57Q!'=-/!sr1S8{!$0?2Q!s9$!$0@F!t0&!$vB$!'=t0!s6/!t@1!$52R!$7W'4O5O3S8|eQ8|!y%4!'MT,5!u1&S8}!s`,!y5$2!sW'PQ8}!s@&!y5&2U!#8O%4}!#8O0fz!#8L%54Q1fQ54!#8L+54O3f3fyfwfofkf6!#}7'!'Bj%!#8S&fw!s5-26!s511!s51I!s5'!%il5!s}'!%if+!'Ao%!%ic0!'7t$!#kh0!%i]1f|!'oEI!'B4&!#5G,!#8I7!#^^PB!#PTF5K!#6|$!#z@$!tT3?f0Q!'C{$f_!#H>BO;!}Q+8xQ54!#5\,2U!$L>9U!#5\$!s+$_!s+$`pB!$aB&2d!%MS<i3_3RN!$ai$_i3`3RN!$bT$`!%N/Bi3a3RI!$bQ$a!%N\F!$cg&!sRC!#4s6!sr4H!sLHI!sLHJ!sLHK!sLHL!sLHM!sL=i3b7HR_copypB213!$b\,3N!wZEc3HM!w-%c!wZHP!sLG2e!yW?d2HW!ty$d!z7$aQ29f6!#9O0!#<v+!&n_,!&VZ$!+M]i!%5v%!s6/!#902~!#:bA6!#:b$8~O!'V;o8!th'!s6,!th290!#:r3!s9$!#:rS3O!%Fy/!s6-!#:rd!tZ&!'\E9t!#Az&!xj&g02g9S91Q1tO1O3!$jO$!$jm,3!$jg$1i3e1!{B%!sI%0i3f2w!$i:$fg02hXQ18Q91O2eo").
Qed.

  Lemma hcrc_step : forall s (m : AM unit) c r,
    common s -> (exists ck, m (mkW s c r) = ARun tt (mkW (iset_check s ck) c r)) ->
    exists ck, (if hcrc_on s then m else aret tt) (mkW s c r) = ARun tt (mkW (iset_check s ck) c r) /\ common (iset_check s ck).
  Proof.
    intros s m c r HCm [ck0 Hm]. destruct (hcrc_on s) eqn:Hh.
    - exists ck0. split; [exact Hm|]. eapply (common_hcrc s s); [exact HCm | exact Hh | reflexivity | reflexivity | reflexivity].
    - exists (is_check s). split; [unfold aret; f_equal; destruct s; reflexivity|]. common_keep HCm.
  Qed.

  Lemma arm_EXLEN_safe : arm_safe EXLEN arm_EXLEN.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeA4 ()) [] "#&txp%1p%2p%3p%4p%5p%6p'2p'3g0000g001KS10g0031g004OS11g005mS12g007KS13f2f1f0O3O1g008fS14g009@S15g009^S16f!sB$2j:S17O3g00<XS18g00=4S19Q13f4f3f2O3O1Q19f5O1O2g00>QS1:Q!tL$@8S1;f6g00@XQ10Q10f0i201spB0120O2!sM%B1S1<Q1;Q1;g00CMS1=g00CmS1>Q1;!to$EFS1?g00EdS1@g00FAS1Ag00F_S1Bf0!sJ$H>S1Cg00H\S1DQ!s%=g00IAS1EO1O1S1FO1S1GO1S1HO1S1IO1S1J!sA%KO1!s/%L!uO$IfS1MO2O1Q!t|,2kVS1NQ1CQ!se%OO1S1P!sD$<Q15!sJ%m4S1Q!s4$!u\,\9S1R!uu%]RS1Sf0g00XJS1Tf1O1O2!v@&1S1U!st';!s%$=Q!v4,O8S1V!wm&nNS1Wf1!s>$R4!t3%SOS1XO2S1Yn010!s#$20000!te%ohS1ZpB0000O4!s-'i214hold!tN$1!s>,Q!sj01!sj$!uF/`4S1[g00;<S1\O1!t0%g9S1]!t01S1^!s1$120Q13f5f4f3O3S1_f5Q1_g00eh!y@'!sL%!sI&5f2Q12Q1_!uW$gGS1`!vp$6f6O1Q!zs$gcS1ag00h>S1bf7O1Q!s5$i\S1cf6f5O2S1d!s:%k:S1ef0f7g00lVS1ff5!s~$n4S1g!{0$4!sO%oRS1hf0!se$3Q14!t8$10nS1i!t0%M!s=-2MS1j!t^%MO3pB1!uf$kO2!s$%i221z!uK$2f3Q17f2O6Q1aQ1b!sZ%aQ1cf5f4O2!s2$eQ17f6Q1ff4O1Q1gf4!te&Q1hQ17!sP$!tJ&Q1i!tE+!s8'jf5!tW0!tT'!t@&!v=%Q!v/$!ua$13jS1l!s>%!sh%AQ1B!s6%LO2!sp$g015JS1mQ1g!t>%CQ!|I%nO2!t4'!sv$!v/&5fS1o!vy%17CS1p!s=%8[S1qf6O1O2O3Q!v?'g01:;S1rf9!{W:Q1?Q1@!tf&8!tf-!}I/Q!}41Q!}/1Q!|\<Q1Vf!s,$!|R$Q!|@6Q!|;5!|3F^Q13f8f7f6O3O5O3f0Q1bf9!x^+9f8!vR&aQ1lf:!wE2:!wE/Q!w@%!sc$nO2S1s!w;4Q1o!v9%p!s3$qf9!w+'!y>':!y+&S1t!yA,9O!yA5!to&:f9!to/;!to2;!to6:!to&!tl89!tl/:!tl3;!tl+u!tl,!u%,v!to,Q1rf=!y@G<O!y@u?O!y@z<f;f:!y@,cf<f;!wE/>!wE2>!wE6=!wE?<!wE/=!wE3>O!#3K2=O!y03!t[,?!t[2?!t[6>!t[?=!t[/>!t[3?!t[4>!t[2Q1rfA!xrG@O!xruCO!xrz@f?f>!xr,!w1$A!w12A!w16@!w1?@!w1/A!w13B!w14A!w14!ss-A!ss/B!ss3C!ss4B!ss0Q1rfE!w|GD!w|vG!w|{DfCfB!w|,!vI'C!vI/D!vI3F!vI4E!vI0f9Q1cfFfE!wG&8Q1Mg00Z[S1wfFO1!s=1L:S1x!s=-4!#AN$Z>S1yQ!sW%Q!sG,!#<{%;YS1zfGO1O2S1{O3!sw+Q1j!t141=8S1|!t12Q1y!sR&Q!sB,!ui'!t#&}!t#$g01>VS1~Q1f!sU%g!sq-5!t6/@2S20!s:$zfHO1f0O3S2!sP$mQ2!#?_$KO1S2!#B7%31ipB112!u4%mQ1{g01AJS23!sQ$DQ!#Id%24!s6$IO1S25O2S26!sy%1}Q26!#AX&!s$,Q1rfJ!zhGI!zhvL!zh{IfHfG!zh,!xZ%wfH!xZ0Q1xfI!xU5w!ua%!sB+!xU%zfJ!xU$27!yV2I!sz2|!sz7!sM$!sB-!yQ'!sz&8!sz&!yL$!sP$g!sl-!yL,Q!yG+K!yG'9!yG&9Q!y?%!y:027Q!xm'28!xm:!v'-J!v'7J!v'%J!v'1K!u/%:!v'2J!v'4!sz6!sM$!sB-!v''!sz&;!v'/!sP$g!sl-!v'7L!v''<!ub&<!v'8:!v',;!v'6Q1rfN!{pGM!{pvP!{p{MfLfK!{p3xfL!xY7!uO$xfM!xY1N!w]%=!xY2M!xY4M!xY7!sz$|!sz1q!sz'>!xY/!sP$g!sl-!xY7O!xY'?!x8&?!xY8=!xY,>!xY8!uo1N!uo%N!uo1O!ts%@!uo2N!uo4N!uo7!sz$|!sz1q!sz'A!uo/!sP$g!sl-!uo7P!uo'B!uN&B!uo8@!uo,A!uo4Q1rfR!{HGQ!{HvT!{H{QfPfO!#?|2!xE$!|c$xfP!xE1QO!#@0%!xB-Q!xB4Q!xB7!v6$!sB+!xB'R!xB%C!xB/!sP$g!sl-!xB7S!xB'D!wy&D!xB7!u/+!t6$!xN,C!xN6!uI-R!uI4R!uI7R!uI%R!uI1S!uI%E!uI/!sP$g!sl-!uI7T!uI'F!tt&F!uI@S!uI1E!uI2Q1rfV!zoGU!zovX!zo{UfTfS!#792jfT!ww4U!ww7!ua$!sB+!ww'V!ww%G!ww/!sP$g!sl-!ww7W!ww'H!wJ&H!ww@V!ww1G!ww4!u5-V!u57V!u5%V!u51W!u5%I!u5/!sP$g!sl-!u57X!u5'J!t`&J!u5@W!u51I!u50Q1rfZ!z+GY!z+v\!z+{YfXfW!z+3|fX!wc7!uO$|fY!wc1Z!wc%K!wc/!sP$g!sP'!wc:[!wc'L!w6&L!wc@Z!wc1K!wc2!ty1Z!ty%Z!ty1[!ty%M!ty/!sP$g!sP'!ty:\!ty'N!tL&N!ty@[!ty1M!ty-Q1rf^!y\G]!y\v`!y\{]f\f[!#<S5j!zw%|f\!wO1]O!#<S+!wL$!ud$g!s>%!wL<_!wL'O!vw&O!wL@^!wL0!tJ+!s=,!yQ-!tS$^!tS%^!tS@`!tS'P!tS&P!tS@_!tS9_!tS0Q1rfb!y'Ga!y'vd!y'{af`f_!y',!w%$!z@$gf`!w%+!#8_'gfa!s;%8!s2&Q1Cg01AgS2QQ!s%/!#Wo$!#z7%2RO1S2SO!#9S0f!sr'm!s2&Q23Q24!t3+!sU+!xO7d!xO'T!xO&T!xO@c!xO9c!xO4f!xOGe!xOvh!xO{efdfc!xO%!#`;%0!x?0c!x?-cO1Q!wn6d!wn-d!wn/d!wnDg!wn'U!wn&U!wn@f!wn9f!wn2!t;:h!t;'V!t;&V!t;@g!t;9!s=,!y%%j!y%Gi!y%vl!y%{ifhfg!~R,!vi7j!vi'W!vi&W!vi@j!vi9j!vi0!sY1k!sY9!s=/rfn!wBGm!wBvp!wB{mflfk!wB,!v/-m!v/9n!s=-aQ1l!ti%!#=S$!uu$pO!#pr4oO!#pr-Q1rfr!vhGq!vhvt!vh{qfpfo!vh&^Q1lfr!v72s!v76r!v70g01BLS2XftfjO!#5J+g00MXS2Yft!#5O&!s2%!{0+0Q11Q1b!uK%cfwf1O2S2ZQ1lf3!tS,i!$/8$ifzO1O3S2[!tR&4!tR&S2\!sQ'o!$/+$o!sQ']!s?'!$0v%jf{!s?%^!s?'|!$-q$|f|!s?%_!u1$yg023^S2`Q1CQ1JO1S2aQ1xf8!y[%`Q1nQ1g!s5%O2Q1yQ2`Q!sI%}!sI1}!#8%&S2bQ1:!xI%p+01BQ1[Q!$5R%Q!$5M&Q13f:p+01@f9O3S2cQ1XQ13g01EQS2df:Q1\O2S2e!sJ-fg01G1Q1\!s`,4g01HVQ1\Q1]!t:%!sX+g031Fg01KkS2gQ1bQ!s|%CQ2Q!$;8%!#?b+!s5%R!#?h+!s$+2S2hO1S2i!xZ$c!tF'2S2j!s8$aQ1lQ!sI%kQ1sO2S2l!s<$!wm'!$+E-!sd$!vE$3S2mQ1tQ!$+#&S2!xM$oO2S2pO2S2qg01LFS2rf:Q2hf8g01MiS2sg01NCS2tg01NeS2uO1g01P8S2v!$,J$Q14Q2tQ2uO1Q2v!th$Q!sB&3eQ2s!#ur$Q\S2w!sW,15Q2w!sR&w!sR0!u1%g01S;S2x!sX%S2y!s]+!uP%2x!sc$O2Q2y!sa-i!t001i!t0%!s=&3eS2z!t_+T[S2{!t_1{!t_&{!u33V:S2|!sR1|!sR&|!sR3WYS2}!sR1}!sR&}!u_9Y7S2~!u_&30!u_3~!u_'30!sa5ZUS31!sa'2!sa231!sa+2!sa5\3S33!sa'4!sa33!sa+4!uS/]RS35!uS035!uS%!s=&3eQ2Xf:!$6H'!#=H$Y!zn%3!#9-%36!#4T%eO?Q2gQ2jQ2pf7!s1$lQ2o!s/$kQ1sg01knS37!zP%6Q!x,'Q!$75$!u',B!xW&B!wT3mSS38!u#18!u#&!s=%3eO6f4O4!tB$mQ2ng01o2S39!s~$of~O1!s0$4Q15f0!|f0!$+%%!$?,%j!}1&f3O6Q!se&j!se+!$6A%f!$#x-!s_%!sR'i!sy&!t<0!$$^-!sF+!sg2fi!{G&f5O6Q!$98$f2O6O4!s$%Q1aQ2iQ2qO2e!wZ$bQ2eO1S3:!s@$!#3[$eQ1\Q2eQ1f!#3E$gf9!$@q-\!#5j'Q2n!#6r$!st&!sl36!t'&;!st=3;!st,!}_,e!uQ&Q!$9P-!t5+1bg01oPS3<Q2fO1S3=O!$=M%g020j!s;&>g022DS3?!s6&@!zD&!tf$3=O1S3AQ3=Q1fQ3@!tg$!s-$!th,AQ3>Q3@!tg/3!$6u&!wO+Q3?Q13Q2df;!#9%$3B!wb$f:O3S3CO1S3DO!$7Q2!u@&2!th$!}B+\O2Q19p+01B!xh&!$Gq%!s9/8Q1y!s%&!#;P&!z=+!#;S'!zO,!s:+|!s:-g024;S3Ef0O1O2f!$LD&2f|Q17f}O6!t5<@!t54@!t56!s:'3EQ17!t1$0O2g01_0S3FQ24Q25O2S3GQ1m!~p$4O2S3H!~~'5!~v%1!#]v$!{C'1000S3I!sK'!sY$Jg01_XS3Kg01`4S3L!t&%f1!}>$000i242Ha!uS$4S3MQ3JQ3K!si'!t'/!sF$NQ!tl%!uO%C!#5H$!te'!s;%D!#3B$!tl%3!sS,E!uh%!t{/!t;&!tc%!sL%FO1!tj,!td%!ta13!sR0!sx0124p-!#L[$!s%3g025YS3Og01a8S3Pg0269S3Qg026eS3R!sI%8`S3S!s1%9IS3TQ!s%'g029hS3UO1O1S3VO1S3WO1S3XO2S3YQ!sf'7NS3Z!sq&7S3[!tJ$nO2S3\Q!t#$Q3WO2S3]O3!sZ%!s<'TQ!t&$2!s6'UO2S3^O3O3O3g02:GS3_!y5$`XS3`Q3PO1O3g01adS3a!s5$g02;3S3b!se$b!tR%;QS3cQ15f4O2f2!s=%Q!s8%6O2S3df7g01bDS3eQ15O1O4O4f1Q!sk-!sT&!zI$ff7Q!sO+f3!sG07O2!sD/O4O4g01bbS3g!s9$g02;oS3hg01cdS3i!s;&1dOS3!#T9$;g01dnS3kg01eNS3lQ!sL&Q!sG'Q!sB$f2S3m!uU%>cS3n!s1%?FS3o!#:_$f]S3!#>G$aO2S3qg02=7S3r!wR$EO2S3sO3S3tQ!sW$Q!sR%!wk%uQ!sM&!$6r%2S3vO3O3S3wg01g@S3xQ!t@$!sb'q!sW&2QQ1FO1S3yO2O3!sD'!su-!#F?%!$7o$3zO1S3{O2S3|!t,%}O4Q1XO7g02=ZS3~!#M~$3h!uz7Q!v99Q!v4$!t^-!u7%40g02><S41!sA,3z!sA%2!tD&Q!t?Ag01c@S43!t[V!vz%MO2S44Q3xQ3|!u_,<SS45!sc7f9O6!tcD!tGBn!s+-}!wV,42O3O3!tf'C!#cZ+S46O2S47O3!tu$!w}%FO2S48!vC4!tGLw!tG-0O3S49O3Q!t2'!t#+O8!s$%g01iO!t%,kO2S4:g01j1f0f2Q2sQ1=g00_TS4;!#Bz%=g01jcf0f2O2Q4;O3dg01kO!w;%f1O3O4S4<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#;C$9i2:4__x!#CH$:i2;4__x!#U2$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__p!t0%?!#7X:!#<N%2`Q2af0O2S4=!#</$f!#RE0f4O2S4>!sB&5O2S4?O2S4@!#F?&f3f!$=q-f7O2!$Um$!#=V2f7!#=:&f8!#=F+f9!s2$46O2f6!s]/4@!sG&!yQ$A!sJ'7!#;%0!s+2128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!#xe%!#;2&Q2SO2!#>}%!$EX$!s0+x!#<%&6Q1|!$MF$!$Mj%xf@O1f7f8fQf5O<i2@7__arith!x]$@i2A6__sat1!s6$Ai2B!s6%2!s6$Bi2C!s6%3!s6$Ci2D!s6%4!s6$Di2E2HP!s2$E!#AI7!#Jj%!#W&':!#AC1!s7'S4BQ3EQ1\!#AC&e!su&!s>&6Q3B!#UE$!sC/!t:1Q3D!t;0!s6&!t<-!s8,!sz&<Q3C!#VF&!t#,9!s<$!s6$i2F3PW0!uX$FO:Q1rp!#Y#$;Q1]Q2f!#M%$:i2G2Hm!{9$Gi2H2El!s2$Hi2I2Ep!s2$Ii2J2Eo!s2$Ji2K2Hb!s2$Ki2L3Ew!s3%Li2M4HCm'!s4$Mi2N3HR!s3%Ni2O3HC!s3%Oi2P2r!s2%Pi2Q2s!s2%Q!#]_0!#]V+2[Q2\Q2]Q2^Q2_Q2b!u@0!#`u'!#[M52c!#m~+!s+V12P!s+$Q!#bt/vO!#bt1=!#59$f!#T~&=!sU0w!sU1f0O3!sI$!sO4y!sO&S4C!#9p%D!sU'rf{!ub1!#cY'f!#dDh}O!#dDyzfyfxO3S4EO5O3i2R2Cf!vr$Rf1!uz6x!vK1S4FQ4;O3Q39g02?iS4G!u%&!uj5;!us\|!us[S4HQ1^O4i2S1x!s;$SQ13fyfxfwO3S4IO5Q!u$+!x2%f0O3i2T1!#K}$Tg033:fxQ1OfyfwfkQ3GQ3IQ3MQ!#Kv,fyO!#Ks1fzO!#Kp4f{O!#KmBf|!#KjIf|O!#Kg3Q!#I5%Q!#I-%!#G[&Q!#GP%Q!#BGV!#B<%!#@e$OO2S4J!#@E'!s^@J!s^-C!$ya/!#AQ,!$yA%O1S4LO!#Dc&O7Q4:Q4<!#?<$!#?0$!#?#$!#]]+1O!#;v%OQ!s`$2f!#6E$@!#9a$!#9W$!#9M$!#9C$O6g034aS4Mg02CkS4NQ11!s%$aQ14!xt,N!sy$EO2S4Og02DES4!{$%X!|<'0O3S4QO3!#>7%c!s9$2S4RQ1ag035;S4Sfx!s:%T!u$'OQ1g!#UF$S4UQ4M!#Wg&!s;$Q1gfxO1!#n3'!s9$y!s[$nO2S4VO2S4WO!#W`%!#V,%PO2Q!u;:!u0$QSS4XQ1;Q4Q!$0d&!tq$Q!tc&!t8,O!#@]&Q1x!s8%MO3O2S4Y!t=1O2Q4MQ!vW@13f{fzfyO3S4ZO2S4[Q!v]/{fz!v]%\!v]-z!vI%]!tj$S!vl'^!s5$!vI8y!vI$!v/P[Q!v&&\!v&+!t>%^Q!u\3Q1rf|!#4;0!#4qe~!#4qZQ!$~W'SQ4Z!#xU%!wJC|f{fz!x2%_!wG0|f{!wG%`!wG-{!w8%a!wG&!wV&b!wG=z!wGT!th+}f|f{O3S4cO2S4d!tk0}f|!tk%e!tk-|!t\%f!tk&!tz&g!tk={!tk:Q1rf~!xFs!#`d%!xIfcO5O3S4hf0!v\=p+01@f~f}!xI%i!v\/!sB'!v_$j!v_-~!vP%k!v_&}!s5%l!v_=}!v_4!t]>A!tF&!t`%m!t`3!sE&1O3S4n!tc,!s<'2S4o!tf&~!s5%pQ!#6/-1O1!#3{$!tr+!w+$gf~!#6+,1O1Q4V!t|/rp+01C!xZwE!xZg!v9%B!v>,!$#{$S4q!$A]$!w-7C!sY,!w1%r!w13!sH%f3O3S4s!w11C!#R#$t!w1%!sN%!s8$u!w404!w44!%00$!sW$!w7-4!w74!t7'D!#S'$v!t7,C!s8%w!t705!t745!t7+C!t7-5!t70!xF&G!xFwI!xFmFp+01E!v+$!xF'xf0!v?&Ff7O2S4y!v?,Ff8O2S4z!v?08!v?48O!#TC,!v?+8!v?2!s{'Gf9O2S4{!s{09!s{49!s{+G!s{-9!s{-!w:&K!w:wM!w:mJ!x2$p+01H!w:'|f0!v'&If;O2S4}!v'0<!v'4<!v'+J!v'-<!v'0!sg-=!sg4=!sg+K!sg-=!sg+!vj&O!vjwQ!vjmN!wb$p+01L!vj'~!#[t%!uo$?!uo4@!uo+N!uo-@!uo-!$2,,R!uikT!uifS50!ul&Qp+01P!wf$O3S51!#6V+!s@%fAO3S52f=g036[!sN$fAf5O3S5!#6g$!v'%!%+2%o!so%1O!sB/!%+k%j!sB7|!sB%|!sB5g038?S54!sG$54!sG-!sD&9\S55!sD%5!sD+!~q'S56!tl0B!tl+PO1O3S57!to0B!to+P!to4B!to+!sB254!sB$!tj%P!tj,Q55!s?%5!s?+!tc'8!{r&T!xxhU!xx^!xS&Sp+01RfCO3S59!$WW0o!%0>$!vS$R!vS%:!vS0E!vS+S!vS4E!vS+S!vS4E!vS+S!vS1E!vS+S!vS/;!tD0F!tD+T!tc%<!tG0F!tG+T!tG4F!tG+T!tG1F!tG+T!tG'S5=!wr&X!wrhY!wreWp+01VfGO3S5>!wr1jfH!v5+V!v5%?!v50I!v5+W!v54I!v5+W!v51I!v5+W!v5,@!s~0J!s~+X!s~4J!s~+X!s~1J!s~+!s?$!#8p'\!w0h]!w0e[p+01Z!$~I-!uf'L!uf+Z!uf4M!uf+[!uf1M!uf+!s?$O2g03;8!uh$fNfB!sQ+!#lS1!${&$!#lS'NO!#lS1!s7'!$/U4\!s`0!s8+!$/U1!s:&O3Q39Q!#cF-!w<8!wEKa!wESS5A!#:8/B!wK&_p+01^fOO3S5C!#c6/!t5$!#c9%!s\$TS5DQ1:!u0%p+01`Q1QQ5BQ5CQ1ffOO1Q5Cg03<\!t#1!uo3!uH%RQ10Q1Sf0Q1TQ1ffPO1O1S5E!#SW%0S5FO1S5!#H^1!v/<!$h5$!so-H!v7BS5I!v/0JQ!uv$!uY&;!uY+5GQ!sB$!#=I$Q5F!uS$O1!vV-Kg01D2!sA'!s?'4g03>=Q!#8K$_!u\&O!$I-%5L!t|&!s7$S5M!s\&Q37!sU%5Lf[!$F%'!tA&!#_/+iQ5!|2$!s@+!$C:+B!sS4B!sS&B!sS438!sS338!sS%!s@,3eO6g02GC!sr$5Q!#PP-!w6'Q13!u^&`Q5EO2S5N!se$fPO3S5OO2!#P\-g02EbS5PQ5Nf0O2S5Q!sR+O3S5RO3i2U2ck!w_$Ug02G]Q38Q3<!wE$L!w>+O1O1Q3O!#@5$?lS5S!vn+!s=%Q5Sg03AB!z['1nO2O1Q3`Q15O1O3O3O2S5TQ2s!#`X+!tu,Q5PQ5LQ5TO2!tA,3O2O4O6Q4N!v+'a!v/0!zT/Q5NO1Q!zF75!|9$RO3Q1lQ5QO!$<Q&U!#]x%!t$D!w2%a!yj&Q!yj'U!wZ+!s9$S5V!{j63Q5U!wp$fQO3S5W!ul6U!w^%X!sM+!#UF$lQ5X!tz,!#3$%b!}VJaO1Q!t^8!}J/Q1^Q5W!$`W0!uzAc!uz&S!uz'Y!uz+!s9$!uw9Y!u0$fSO3!ut6Y!ut%Z!sJ,!ut'!$wV+!tcAd!tc&T!tc'[!tc+T!tc=[!uF$fT!tc8[f!so$\!sJ,!tc'\O!#7S&f!wQJe!t\+UO!#97D!#=F$!uP&e!uP&!s_$!|#%dfU!#=W-!v6?f!sd&V!v6']!tX+V!v6=]!tG$fV!v68]f3!tU%!sG%!v3'P!t@&g!t@&W!t@%f4!~`%!#:-6!vD3h!tj+X!tj8S5!$|A1Z!#9E/_!vS,h!tS&X!um'`!ti$fXO3S5a!#<b3j!#<b/!#:+/iQ5^Q5_Q5a!uy-`f5O2S5b!s{-cf1!s^2!tl$Q5!$]_%Q!sT&g03Abg03CCfXQ1MO!#|f$S5dO3S5eg03DdQ!t#-faQ5bQ5dQ2!tw$h!sB&^Q2s!$Zu,!v[&!#9I$!$[4,5b!sE0!#9{'2w!sX0!$[5$!sS%w!sS4!$Zq&!sY+S5fO!$XU1x!sd$O2Q5f!$[6-!t431i!t4%!s@,3eS5g!td'{!td4{!td&{!u95|!sS4|!sS&|!sS5}!sS4}!sS&}!uf;~!uf-h!uf3~!uf+h!s_331!s_-i!s_231!s_+i!s_43!s_-j!s_33!s_+j!#?3,5!uN335!uN%!s@,3eg03FI!|d-!$[?,5bO1S5kO2Q1mQ5k!$[?+g03Gfp!zD%fPO3f0Q!wn$g03IIg03Io!sZ%1gQ5dO1S5lQ1nO2e!$&+7!uN-m!$O#2i!u3%!$O#3jO!$&83S5n!$O&5k!$&>4S5o!$O,;kO!$&D3S5p!$>V/3OQ3PQ3Q!$N$'bIS5q!s1%c2S5r!s1&SS5s!$Fy%!$Ma&V!#K<$^O3Q3_O2!$'F&O3!$'H+!$L7,2O2!$Lp2!$'f$f3!sH&3O2!$Lm$!$L[+!$+&'!$F&WsQ41Q3v!$&v%S5t!$FyB!$,8]!$Iy&4!%TA$5u!$,=&!$HY95!$HY/5tO8O8!$+f:!xW$8!s+$9!s+$:!s+$?S5v!$Cj04Q15f0f!#R1&8Q1Mf3!#:5$!sC&2f3!$9g3!$Ap6?S5w!$A[-k!$A[%S5x!s8-!#\E$!s0%f]O1fHfvO6!$-H,!$-B/i2V!$@o$!uS%V!~R'o!|d$!ss&!$>4$!|h05mQ5nQ5oQ5pQ5vQ!tg$!tU1j!s0,!tU$D!tU?!tK1j!tK&j!tK\|!s0,!tK$@!tKM|!tK&|!tKE!$IC8!}t$g03JUQ3^!}|+Q3Z!s+$[!zR$aO2S5y!}^&!sE/\!$Xr,XO1!~+%!sG$!~_$Q!~Z$Q5sQ1!%\:$3YO3!sb&5yQ3]!#AF$!~\&!~^?!~L02!s<1ff6!$XJ,!s2-!$Y#4!sg&6!s6'df4!sU0!#3@m!$P{-t!$Vt53y!~D%z!uv%!sF12QQ3{!sF%{!sF$41!sx1!$X1'vO3Q49O3S5|!sk,5u!vu$!$V@G!u=A5{Q41Q!#49+!sr_!$:o$5z!srJ!#6H\40!#68A8!$Wk0!x6F!x0-44!wx%xQ5!$Y$&!$U}&!#6|Q;!s+$<!s+$=!#76$!$Sw9!~J%!$R8$!$Sp&4!|@$4?O!#a//f1!$Rz'2!#`w+f!#jb$!#b>%f6!&1X$8Q1Of!%-e&8Q1Mf5!$T,/!$Tg&!$F%$!$U+,5O2Q4A!#?V2!#8bE!$ST4?!#5c%|!%F&,!#5g-!#5{+x!s0,f]O1f>f@fMfvO;!#6#B8!$Q</5!%;b$!uO%5l!uO0!t3&f!sH-!tO%!s8$!#Cq$;!#Lr%i!y@$!#Mq'!$NY55eO5O3e!$QM'!sX2!#L]%!sJ+!#Rt3!#N|%!#Vy0aO5g02eTS5}!sV'!sP3!sN&7O6i2W3HC!#]=$Wi2X4STEP!s4$Xf1f0O2n20!#P@&12!s/&i2Y1H!sK$Y!s+$U!sQ+1!sQ,12S!sQ$Z1e!w,$Z!uZ&`!uZ1!#Qq;_O1Q5M!#YbFK!v?>G!s+$I!sV%S5~!sY&CO5S60Q!v@0GQ5~!sC&7O6!t|/60!t-6!#ip,5A!u}$1S61!t-,!t'$5!sW'QQ61!t',i2[3PH!$ZQ$[i2\2_!vm%\i2]3El!$_A$]!wG21!wG,!wB%i2^3E!$_n%^!sSE_3Eo!sS%_!sS?212Y!us&!%hb1!#psYSO!#ps]52!xK&i2`3Hb!u6%`i2a3Hn!s3%a!upEb3HP!sS%b!sSEc3HR!sS%c!sSEd2EQ!s2$d!{i2!sR6e2r!s~%e!sR7!|=%!sR%f0O1!$H5;_!$H5&`!$H5'!$E+$b!$H54!sj;d!sj'e!sj+!$D'$g!sj2Q!$Ac84i!sg'j!sg+!$A3$l!sg+!sY3m!sY'n!sY+!$?~$!$?u$!$?M'!$MA0!s8$M!#}w&Q!$=U24r!s|'s!s|+!$<q$u!s|,4!s|44!s|11aQ!$<>%w!s\,5!s\45!s\-Q4xf0Q!$9[%z!s\,8!s\48!s\/1aQ!$9$%!$8U'!sT1!&@\&O2Q!$6]$}!sT,<!sT4<!sT,!sL+=!sL4!%'W'!$3k$m!$3h%!sL2@!sL&g03K!&:7$!$3R+50Q51Q52f=Q53Q!$/V$57Q58Q12Q59O1f0Q5:Q!$&]$5<Q5=!s?$>!s?%?Q5@g03Ljp+01Zp+01Yp+01XfJp+01TfBf5f1!%25&7!s+$ef0p+01[Q1fp!$%H&g!s0&O4Q1ef1p!#~D$f!#|V$gfLO1O4!#?A&012!%H%%!tB$O!%Ds/!s9+!%Dv0!t7+!&9~-2g!sj&[!sj5[!sj/S6!#Z\%!t^%!sj+fWQ62!%-e&!s`'\!s`+!#C@$!$a6%!%4p$2O1Q4;!%5~'RQ1Mf0O6!sO/Q1M!$aS&63!$aS$1`Q1=Q6!$e,$=p-0f0g02_PS64Q3Ki2f1bn0112f!#6z&!t,$Zg02_mS65Q4;!t3$64g02`IS66!uD&N!uD&f0O!$mi$Y!s+$Ri2g2F!sk%g!#7Y%\!&O_$!v}$!x#&X!x#+X!x#&!sG&[Q1ffK!x$%K!x$,e!%2%%Z!#z9$VO6O!#G5$\!s+$^!#?z<!#68$!s+$_!sL?212YO9i2h3Hh!#75$h!s+$`!#8;B!s+$b!sLHc!sLHd!sLH!#8{Gn21!sD'2!s/$!s'$i2i1o!uh$i!#BO6PQ1;Q4H!#AQ%67!#<_$4I!#@I%;!sN,67!s@&7O!$x`$R!zK&4Fg00_4S68O3!#kr'fzQ1Y!sW%Q1XQ4Ig02`h!sB$XQ4IO3g02[RQ!$lO%g02\4S69!|k&!s<%3S6:Q4DO2!$j3+z!|{-2!{Q$9!}F/f{!~/1!|:&f1O1Q!tl%!sR-~!sR/!$kO/!sH'|!~91;!}3,4;!sx&f!yT%R!s+$Z!&`V$2_7Q6;O!$lC,68!tO+`!s9/!}\,Q3KQ64!}R7Q65Q68!}M&Q66!#4-2!&J8-3!}V/0!}V$j1n!s1$jf0O1i2k1rn10212f12k00021012Z1112jf2O!#Eb$fi2l2r!|4%lQ6:f4fzfxfpflf7!#nA'!$k>$f6f0O1!s;'ofx!#M$$!s5%j!s51|!s5%g03N!#~W$8g03O<!s1+P1O3!$4=/x!#Mu/!s5%O2O4!#O0%gQ1rfz!{41!#Mt54I!#Dj%!v0%!w%&1020101f0!uj&R!up'm4TAIL!s4$mi2n3HL!v#%ni2o3Hb!#TK$oi2p3HC!$xx$p!}x=i2q3RNO!sM$qi2r3RNI!s3$r!#E'Ds3RIN!s3$s!sSEt3RH!t5%ti2u2RB!s2$u!s_C!#F,Dv3RPL!s3$v!sSEw2R!sR%w!sREx2R!#Pp$x!sREy3RN!#M1$y!sSEz2R!sR%z!sRE{2R!w%%{!sR=i2|7HR_copy!xw$|i2}3HW!w$%}i2~3HWF!s3$~!wnD303HM!sS$30!sSE12HR!sR$1!u@D322HC!sR$2!u@>332HWpB2133i343H!%%G$34Q1rf6!|W1!#N},!$z2,5O!%a|t8O1!$|^v_!#YJ+!uR$g03PVS6<Q!$7p%!sl$Ei351E!vV$5!s+$!#BM$ki361c!s7$!#;0$0i372w!w3$37g02hXQ17Q6<O2eo").
Qed.

  Lemma arm_OS_safe : arm_safe OS arm_OS.
  Proof.
    intros w0 s c r HW E HP. unfold arm_OS.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR.
    destruct (NEEDBITS_spec c 16 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    - eapply POST_bind_run; [exact EQ|]. cbv beta iota.
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_phi r r1 HP1) as PH1.
      aflat. arun HOLD_eq. aflat. arun gs_eq.
      destruct (hcrc_step s (CRC2 (ir_hold r1)) c r1 HMF ltac:(eexists; reflexivity)) as (ck & STEP & HCk).
      aflat. eapply POST_bind_run; [exact STEP|]. cbv beta iota. aflat. arun INITBITS_eq. arun set_mode_eq.
      apply (POST_arm EXLEN arm_EXLEN _ _ _ _ arm_EXLEN_safe).
      + winv_split.
        * core_keep HC. apply CORE_length; exact HC.
        * apply REGS_init. exact HR1.
        * split; [common_keep HCk|]. intros _. cbn. lia.
        * rewrite Eo1. exact HWF.
        * rewrite Ep1. exact HWB.
      + reflexivity.
      + phi_norm E HP. lia.
    - eapply POST_bind_leave; [exact EQ|].
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & _).
      apply (WINV_regs s c r r1 HW0 HR1 Eo1 Ep1). rewrite E. intros X; exact X.
  Qed.

  Lemma arm_TIME_safe : arm_safe TIME arm_TIME.
  Proof.
    intros w0 s c r HW E HP. unfold arm_TIME.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR.
    destruct (NEEDBITS_spec c 32 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    - eapply POST_bind_run; [exact EQ|]. cbv beta iota.
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_phi r r1 HP1) as PH1.
      aflat. arun HOLD_eq. aflat. arun gs_eq.
      destruct (hcrc_step s (CRC4 (ir_hold r1)) c r1 HMF ltac:(eexists; reflexivity)) as (ck & STEP & HCk).
      aflat. eapply POST_bind_run; [exact STEP|]. cbv beta iota. aflat. arun INITBITS_eq. arun set_mode_eq.
      apply (POST_arm OS arm_OS _ _ _ _ arm_OS_safe).
      + winv_split.
        * core_keep HC. apply CORE_length; exact HC.
        * apply REGS_init. exact HR1.
        * common_keep HCk.
        * rewrite Eo1. exact HWF.
        * rewrite Ep1. exact HWB.
      + reflexivity.
      + phi_norm E HP. lia.
    - eapply POST_bind_leave; [exact EQ|].
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & _).
      apply (WINV_regs s c r r1 HW0 HR1 Eo1 Ep1). rewrite E. intros X; exact X.
  Qed.

  Lemma arm_FLAGS_safe : arm_safe FLAGS arm_FLAGS.
  Proof.
    intros w0 s c r HW E HP. unfold arm_FLAGS.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HWb HCk0].
    pose proof (CORE_length s HC) as HL0.
    destruct (NEEDBITS_spec c 16 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    - eapply POST_bind_run; [exact EQ|]. cbv beta iota.
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_phi r r1 HP1) as PH1.
      aflat. arun HOLD_eq. aflat. arun us_eq. aflat. arun gs_eq.
      assert (BADc : forall msg, POST w0 (go_bad msg (mkW (iset_flags s (swrap32 (ir_hold r1))) c r1))).
      { intros msg. unfold go_bad. arun set_msg_eq. rewrite set_mode_eq. apply POST_ARun.
        - winv_split.
          + core_keep HC. exact HL0.
          + eapply REGS_cview; [exact HR1|reflexivity|reflexivity].
          + intros _. exact HCk0.
          + exact I.
          + rewrite Ep1. exact HWB.
        - phi_norm E HP. lia. }
      acase C1; [apply BADc|]. acase C2; [apply BADc|].
      assert (HCm1 : common (iset_flags s (swrap32 (ir_hold r1)))).
      { split; [exact HWb|]. intros _. exact HCk0. }
      destruct (hcrc_step (iset_flags s (swrap32 (ir_hold r1))) (CRC2 (ir_hold r1)) c r1 HCm1 ltac:(eexists; reflexivity)) as (ck & STEP & HCk).
      aflat. eapply POST_bind_run; [exact STEP|]. cbv beta iota. aflat. arun INITBITS_eq. arun set_mode_eq.
      apply (POST_arm TIME arm_TIME _ _ _ _ arm_TIME_safe).
      + winv_split.
        * core_keep HC. exact HL0.
        * apply REGS_init. exact HR1.
        * common_keep HCk.
        * rewrite Eo1. exact (proj1 HWF).
        * rewrite Ep1. exact HWB.
      + reflexivity.
      + phi_norm E HP. lia.
    - eapply POST_bind_leave; [exact EQ|].
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & _).
      apply (WINV_regs s c r r1 HW0 HR1 Eo1 Ep1). rewrite E. intros X; exact X.
  Qed.

  Lemma aux_ref' : forall f s c r, aux ivar_ref f (mkW s c r) = ARun tt (mkW (f s) c r).
  Proof. reflexivity. Qed.

  Lemma wbits_step : forall s c r v, CORE s -> v <> 0 ->
    exists s1, (if is_wbits s =? 0 then us (fun s0 => iset_wbits s0 v) else aret tt) (mkW s c r) = ARun tt (mkW s1 c r)
      /\ CORE s1 /\ is_wbits s1 <> 0 /\ is_flags s1 = is_flags s /\ is_check s1 = is_check s.
  Proof.
    intros s c r v HC Hv. destruct (Z.eqb_spec (is_wbits s) 0) as [W|W].
    - exists (iset_wbits s v). split; [reflexivity|]. split; [apply CORE_wbits; assumption|]. sacc. repeat split; try reflexivity. exact Hv.
    - exists s. split; [reflexivity|]. split; [exact HC|]. split; [exact W|]. split; reflexivity.
  Qed.

  Lemma arm_HEAD_safe : arm_safe HEAD (arm_HEAD ivar_ref).
  Proof.
    intros w0 s c r HW E HP. unfold arm_HEAD. arun gs_eq.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [Hwb8 HCk0].
    pose proof (CORE_length s HC) as HL0.
    pose proof HC as (_ & _ & _ & _ & _ & _ & _ & _ & C9 & _).
    acase Cw0.
    -
      apply Z.eqb_eq in Cw0.
      assert (HWb : is_wbits s <> 0) by (intros W; exact (proj2 (C9 W) Cw0)).
      rewrite set_mode_eq. apply POST_ARun.
      + winv_split.
        * core_keep HC. exact HL0.
        * exact HR.
        * split; [split; [exact HWb | exact HCk0] | exact (Hwb8 Cw0)].
        * exact (proj1 HWF).
        * exact HWB.
      + phi_norm E HP. lia.
    - aflat.
      destruct (NEEDBITS_spec c 16 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
      + eapply POST_bind_run; [exact EQ|]. cbv beta iota.
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_phi r r1 HP1) as PH1.
        pose proof HR1 as (_ & _ & _ & _ & _ & _ & [RB1 RHO1] & _).
        aflat. arun HOLD_eq. acase Cgz.
        *
          apply andb_prop in Cgz as [_ Cgz]. apply Z.eqb_eq in Cgz.
          aflat. destruct (wbits_step s c r1 15 HC ltac:(lia)) as (s1 & STEP & HC1 & HWb1 & EF1 & ECk1).
          eapply POST_bind_run; [exact STEP|]. cbv beta iota.
          aflat. arun us_eq. unfold CRC2. aflat. arun us_eq. aflat. arun INITBITS_eq. rewrite set_mode_eq.
          apply POST_ARun.
          -- winv_split.
             ++ core_keep HC1. apply CORE_length; exact HC1.
             ++ apply REGS_init. exact HR1.
             ++ split; [exact HWb1|]. rewrite Cgz.
                change (adler_canon (icrc32_upd icrc32_init [31; 139])). exact gz_magic_crc_canon.
             ++ split; [rewrite Eo1; exact (proj1 HWF) | rewrite Ep1; exact (proj2 HWF)].
             ++ intros W. exfalso. exact (HWb1 W).
          -- phi_norm E HP. lia.
        *
          aflat. arun BITS_eq.
          assert (BADc : forall msg s1 r', CORE s1 -> REGS c r' -> is_flags s1 = is_flags s -> is_check s1 = is_check s ->
                    ir_put r' = ir_put r -> (is_wbits s1 = 0 -> is_wbits s = 0) ->
                    64 * ir_have r' + 8 * ir_bits r' + 8 * ir_left r' <= 64 * ir_have r + 8 * ir_bits r + 8 * ir_left r ->
                    POST w0 (go_bad msg (mkW s1 c r'))).
          { intros msg s1 r' HC1 HR' EF ECk Ep Ewb Hm. unfold go_bad. arun set_msg_eq. rewrite set_mode_eq. apply POST_ARun.
            - winv_split.
              + core_keep HC1. apply CORE_length; exact HC1.
              + eapply REGS_cview; [exact HR'|reflexivity|reflexivity].
              + rewrite EF, ECk. exact HCk0.
              + exact I.
              + intros W. rewrite Ep. exact (HWB (Ewb W)).
            - phi_norm E HP. lia. }
          acase Chk; [apply BADc; [exact HC | exact HR1 | reflexivity | reflexivity | exact Ep1 | intros W; exact W | lia]|].
          aflat. arun BITS_eq.
          acase Ccm; [apply BADc; [exact HC | exact HR1 | reflexivity | reflexivity | exact Ep1 | intros W; exact W | lia]|].
          aflat. arun DROPBITS_eq. aflat. arun BITS_eq. cbv zeta. sacc.
          rewrite (wrap32_id (ir_bits r1 - 4)) by lia.
          set (r2 := irset_bits (irset_hold r1 (Z.shiftr (ir_hold r1) 4)) (ir_bits r1 - 4)).
          assert (HR2 : REGS c r2).
          { subst r2. rewrite <- (wrap32_id (ir_bits r1 - 4)) by lia. apply REGS_drop; [exact HR1 | lia]. }
          set (len := BITSv (Z.shiftr (ir_hold r1) 4) 4 + 8).
          assert (Hlen : 8 <= len).
          { subst len. rewrite BITSv_mod; [|apply Z.shiftr_nonneg; lia|lia]. pose proof (mod_pow2_range (Z.shiftr (ir_hold r1) 4) 4 ltac:(lia)). lia. }
          aflat. destruct (wbits_step s c r2 len HC ltac:(lia)) as (s1 & STEP & HC1 & HWb1 & EF1 & ECk1).
          eapply POST_bind_run; [exact STEP|]. cbv beta iota.
          aflat. arun gs_eq.
          acase Cws; [apply BADc; [exact HC1 | exact HR2 | exact EF1 | exact ECk1 | subst r2; sacc; exact Ep1 | intros W; exfalso; exact (HWb1 W) | subst r2; sacc; lia]|].
          aflat. arun aux_ref'. aflat. arun us_eq. aflat. arun set_adler_check_eq. aflat. arun HOLD_eq. aflat. arun set_mode_eq.
          rewrite INITBITS_eq.
          apply POST_ARun.
          -- destruct (negb (Z.land (ir_hold r2) 512 =? 0)).
             ++ winv_split.
                ** core_keep HC1. apply CORE_length; exact HC1.
                ** eapply REGS_cview; [apply REGS_holdbits; [exact HR2 | exact HB_0] | reflexivity | reflexivity].
                ** split; [exact HWb1|]. intros _. exact adler_canon_1.
                ** subst r2. sacc. rewrite Eo1. exact (proj1 HWF).
                ** intros W. exfalso. exact (HWb1 W).
             ++ winv_split.
                ** core_keep HC1. apply CORE_length; exact HC1.
                ** eapply REGS_cview; [apply REGS_holdbits; [exact HR2 | exact HB_0] | reflexivity | reflexivity].
                ** split; [|cbn; lia]. split; [exact HWb1|]. intros _. exact adler_canon_1.
                ** subst r2. sacc. rewrite Eo1. exact (proj1 HWF).
                ** intros W. exfalso. exact (HWb1 W).
          -- lazymatch goal with |- _ < PHI ?w => set (PW0 := PHI w) in *; clearbody PW0 end.
             pose proof (rank_le3 (if negb (Z.land (ir_hold r2) 512 =? 0) then DICTID else TYPE)) as R3.
             unfold PHI. cbn [w_s w_c w_r]. subst r2. sacc. revert R3. sacc. intros R3.
             unfold PHI in HP. cbn [w_s w_c w_r] in HP. rewrite E in HP. mred_in HP. lia.
      + eapply POST_bind_leave; [exact EQ|].
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & _).
        apply (WINV_regs s c r r1 HW0 HR1 Eo1 Ep1). rewrite E. mred. intros _. split; [|exact HCk0].
        intros W. rewrite W in Cw0. discriminate Cw0.
  Qed.
End HeaderArms.
