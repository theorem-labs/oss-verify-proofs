(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeA4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 481 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateSafeA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeA4 () := KReplay.lz_vm "#$lkI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState2iw00!s|t=i!s3%_state!t/v5icall!t#xregs00C!t#f?Ref!t&'afeD4WINVK!x0w1I47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!u]i!t\07is_mode!t#t5EXTRAC56Stdlib6ZArith6BinInt1Z2le!wyw3PHI!s~vK=POST_bind_run!x+29Datatypes4unit!wlv2gs!wguabind!uA=bool!uAwAMC!tB<negb!yI<3eq!sC=4land!t{t8is_flagsK!}L?2!sD=8positive!sKI3!t6@1!ynvr!w5=ltb!#3uur_hav!#3ut9is_length!t%g;!t%&Arms7hcrc_on!s~s9crc_input!v't4aretK!#4S@!ycvur!szt:irset_next!t&{!zMk6ZIface6wrap32!|e=su!#59=add!}&x!v_x2u!#:4t;iset!~$&K!#::@2!sFB1!}hs8set!#Acx4NAME!t}tarm_!t#k!t}06ale!|Dj!#BG1H5gs_eqC!#GE66eq_!#@@4!sB%3and!#I{yCORE!t#xREGS!t#w2MF!#3Jwhol!#4Kxbits!v#xW!v#u8is_w!u#k!|c1ir_!#>Ki!v#36common!#NK=t!uExo!uEi!#<H%7arr_len!tyt9ic_outbuf!~FxPOST!zFv!#Dkz7ir_lef!zGx2HB!y#sget!#B,<pow!#N5F!#>hg@!ub1A1;CORE!#K[m!#;q3us_eq!{tv!#@un!u'3;!t''!u1j!#ZG28POST_armC:!xAu4:HeaderArms=!#B<&_safeK!#?{;1!u\w9!yq$keepK!#b#:1!#Zx;6option!#Aeh5ZProg3blk!zGt=is_window_!t,w8is_wsiz!#W2x!u/%!u'y!#Y7w!t$$!#P5w7is_wrap!t#xlens!u$yor!z2ycode!u%ysane!#;R;>pow_pos_nonneg!#M\74True00!sj<:pow!sf&!#T&<list01I4!sj&9micromega:ZM!s1';!t#%!uo$!#oY-!sr80K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!sMI5!t?E7!#i8=N02!v^<8B!uL&C!yO@CZ!sT$Checker_sound!sXA=!sX0C!yC<4fi!#mWh!#=B2;!#N;$_keep!#3Wxheck!#Y$78!#Y$$_!#ent3w_s!s{wc!s{w!#oJ=mul!xbvD4rank!#5yA2K!zv@!#5y/2!}VD5Psatz06!sOK5!sOK7!sOK!#ee<3nat!sEC1!v+N1!#8_?3!sD@2!#7%E8!sJF3!#5aD!uh=!#HP&2!#6uH!#86E!t]F5!$0Js4are!$0IxH5gr_eq!}n<8ltb_spec!#>y;8BoolSpec!#?E3!#M9&x00K!v0y!#vYt:iset!#87$!#OW9x!tDxcrc32_up!#;_g!#ZT%9arr_slic!#L2g!#TQ3!#<]&hcrc!u+n3arr!|Ot7codeptr!zHv!$=$11!#>^;trans!sD87f_equal!|4z2!s~z3!{nt6wset!#@~h!{j'!#~c$_id!#9aE:!sJF7!sJ<!#K@$!#;=F!#9]E4!#8:wu!#8:@eq!#8:A7reflect!|Uv!$DM%1!tl<7add_0!#E9=7sub!sG$!|q73not!#:=75False00!#8<7!#TU$!~199!s_$_!#L:xH7aret_eq!#DBJ4!yi>3Pol01!$:O?3!u:w9!$$K$!#hNy;abind_asso!#9ug!$8@/arm_!$G=$!u0v8arm_saf!$IAwLEN!v+s8NEEDBITS!t#s4HOLD!s{tCRC2!uytINIT!uy$!#oS~rms>!z8+!y8l!}M3=!x='!#8:6!#Fd%or!#K4x6pulle!#[Dw:!t%%!$%Aj!#?~0ir_re!s~u5ir_in!v+~_phi!#:=wHOLD_eq!{u~!{u$9hcrc_st!#`_h!#DB%5wrap8!#?-;6shift!$GH{!$4Aw!$GH&!$8Gi!$#23!#5U&!#=bi!wO&<!#Hk%rang!#5AvK9REGS_init!#FQ;:comparison!#D33!sL9!#b,N!#B6vK?!$]y+!$Cdk!$/z39WINV_reg!#Qi,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#vJ<;le_preorder!#=jr!#Ck%LEN".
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
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeA4 ()) [] "#-=:p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g001FS11g002gg004@S12g005YS13g0072S14f2f1f0O3O1g008HS15g008bS16g009@S17f!sB%:YS18O3S19g00<0S1:g00<LS1;Q14f4f3f2O3O1Q1;f5O1O2g00=dS1<Q!tO$?FS1=f6g00?fQ11Q11f0i201spB0120O2S1>!sP%A:S1?g00BQS1@Q1=Q1@g00C1S1AQ1@!tY$DES1Bg00DcS1Cg00E@S1Dg00E^S1Ef0!sJ$G8S1Fg00GVS1GQ!s%=g00H;S1HO1O1S1IO1S1J!s2%KO1S1L!s2%MO1!s/%N!uO$H`S1OO2O1Q1?Q12!tq%I>!s1$2f0i211r!uO$1O2S1P!s>$?!uB%!s%$AQ1=O1Q1BQ1C!s7$6g00JRS1Qg00JoS1R!u<&LHS1Sf1O1O2Q!s;%Q!s6%n010!s#$2!x[%TQ!t_-=!t9'!t6%g00McS1Uf1!s2$O;S1VQ1T!s3$PUS1WQ1=g00QkS1XO2S1Y!t'1!ss$!s|&g00RKS1ZQ!y_$S_S1[g00U;S1\f0g00VWS1]g00WiS1^!u$+@Q16Q1QQ1Rf!tq$Sf3!uH'!s6,!uH3_O2!y]&XFS1`g00XcS1a!sx%_O2O2!w$&1!tf%Z<S1b!yY%[PS1cf0Q1]Q1^Q1S!tT4!zf$Sf4!tT'!s6,!tT1!tQ%!za&1pB!s:$4!s-'Q!vH01!vH,!t;%>!s/'!zv%!x\'!t\&!wt&W!yR%\mS1dO2S1e!s9+]MS1fO2S1g!v83h!t_%S1iO4S1j!t]%S1k!th$121O4Q!s[0!th$!z7/f0!y=-b!tu$!vM$OO2S1l!ue'!xf2]mS1mg00_FS1n!w;'`\S1o!v61S1pO4S1qg00b5S1r!t@$i222okn01122!u?'!t6$2S1s!u-&0Q14f5f4f3O3S1tf5Q1tg00cMS1u!#39&!sO%!sL&5f2Q13Q1t!{0$dgS1v!xQ$7f6O1!|b%eCS1wg00e^S1xf7O1Q!s5$g7S1yf6f5O2S1z!s:%hPS1{f0f7g00igS1|f5!s~$k@S1}f5O!vu$wg00lYS1~f0!se$3Q15!t8%n0S20!t0%O!s=-oJS21!t^%OO3pB1000S22O!s$&i231z!uK$3f3Q18f2O6Q1wQ1x!sZ%wQ1yf5f4O2!s2${Q18f6Q1|f4O1Q1}!{$$4!sA$~Q18!sP$!tJ&Q20!tE+!s8'1f5!tW0!tT'!t@&!v=%Q!v/$!ua$10bS23f7O1g012=S24Q!v%%Q1FQ1JO1S25!sf+!ug%12YS26!vY%141S27!s=%5DS28f6O1O2O3Q!uw'g016_S29f9!z''@!#4i,!|C-DQ1Ef8O1Q1NO2!|K&S2:!#6}'Q!#6cG!~\&!#6D%9!#6T19!#4232;!#6T=Q1Uf9O1Q1VQ2;O1Q!#65>Q1Z!tm$[Q1\!#4F+!#5t;;!#5t1;!th5<!#4I$Q1`Q!#5j%!s9$!#5j-!~90!#5`A<!#5`1<!#5`c!#4<@sQ14f8f7f6O3O5O3f0Q1x!vm%!{Y$9f8!ym&wQ23f:O1Q!z;%8O1Q!z32Q26!s=%7!s3$8!xG%!{n/:O!{\%S2=!{q,9O!{q5!tL&:f9!tL/;!tL+9!tL&S2>!tO29!tO/:!tO3;!tO+?!tO,!td,@!tR,Q29f=!{sG<O!{s0!{p`=!{p2=!z-5A!{pB!s,$VQ2AO!{pp?!{p2?!th5B!{p5B!{p^@!{p2@!{p~!{p+<f;f:!{p,yf<f;!z@/>!z@+<!{f9<!z=/=!z=3>O!#8V2=O!{c3!t;,?!t;+=!t;9=!t;/>!t;3?!t;4>!t;2Q29fA!{JG!s6$!{JjA!{J2A!y`5C!{JB!{B$VQ2CO!{JpC!{J2C!th5D!{J5D!{J^D!{J2D!{J~!{J+@f?f>!{J,!z%$A!z%+?!z%9@!z%/A!z%3BO!z%3AO!z%2!ss/A!ss/B!ss3C!ss4B!ss0Q29fE!ztGDO!ztmE!zt2E!y25E!ztBEO!zt%!s-$!ztmG!zt2G!th5F!zt5F!zt^H!zt2H!zt~!zt+DfCfB!zt,!ya'C!ya/D!ya3FO!ya3EO!ya/f9Q1yfFfE!z_&:Q1OQ1afF!uX%!s8+R!s8-!sp$!vh%!t,$!sB'!#H/&88S2G!w\%S2HO3!sm,21!t#2g019RS2I!t+6!sR%Q!sB+!uZ+!t#&J!t#$g01:kS2KQ1|!t[%}!sq-6!t6/<BS2L!si$GfHO1f0O3S2MO2Q24Q2MQ1FQ1MO1S2NO2O2i241ipB1124!~~$4Q2Hg01=US2O!sQ$GQ!#ZF%2P!s6$KO1S2QO2S2R!sy&JQ2RO2!s$3Q29fJ!}qGIO!}qmJ!}q2J!|/5S!}qBJO!}q%SO!}qpL!}q2L!th5T!}q5T!}q^M!}q2M!}q~!}q+IfHfG!}q,!|s'H!|s4I!|s7!xy$!sB'!{m&G!xC%S2U!|n2I!sz12I!sz6!sM%!sB,!|i+!sz&V!sz%!|d%!tL$}!sl-!|d,Q!|_+K!|_'W!{d&WQ!|W%!|R1UQ!|,+V!|,9!v'/J!v'7!zG$!sB'!v'+K!u/%X!v'2J!v'4J!v'7J!v'%!sz08!sz'Y!v'/!tL$}!sl-!v'7L!v''Z!ub&Z!v'8X!v',Y!v'6Q29fN!#30FMO!#30lN!uO%!s6/!}F3[!#30ANO!#30$[O!#30oP!th'!s6,!th3\!#304\O!#30\Q!t@'!s6,!#30~!#30$MfLfK!#302R!#5~&!{q1!xg$R!#5$%!{q+!x1$S2]!{q2M!{q4M!{q7M!{q%!sz08!sz'^!{q/!tL$}!sl-!{q7O!{q'_!{P&_!{q8]!{q,^!{q7!uo2!yy$R!zk&!uo+O!ts%`!uo2N!uo4N!uo7N!uo%!sz08!sz'a!uo/!tL$}!sl-!uo7P!uo'b!uN&b!uo8`!uo,a!uo4Q29fR!~`GQO!~`mRO!~`1R!|v5c!~`BRO!~`%cO!~`pTO!~`1T!th5d!~`5d!~`^UO!~`1U!~`~!~`+QfPfO!#I]1!uF%PO!{]$P!{]1QO!#Ii%!{Z-Q!{Z4Q!{Z7Q!{Z%Q!{Z1!xp$S2e!{Z/!yx$}!sl-!{Z7S!{Z'f!{9&f!{Z8!u/'!z$%!{f+e!{f5!uI/R!uI4R!uI7R!uI%R!uI1S!uI%g!uI/!zd$}!sl-!uI7T!uI'h!tt&h!uI@S!uI1g!uI2Q29fV!~/GUO!~/mVO!~/1V!|E5i!~/BVO!~/%iO!~/pXO!~/1X!th5j!~/5j!~/^YO!~/1Y!~/~!~/+UfTfS!#=i121!#4}&!{7-U!{77U!{7%U!{71!xC$S2k!{7/!yK$}!sl-!{77W!{7'l!zb&l!{7@V!{71k!{73!u5/V!u57V!u5%V!u51W!u5%m!u5/!y{$}!sl-!u57X!u5'n!t`&n!u5@W!u51m!u50Q29fZ!}DGYO!}DmZ!}D2Z!{Z5o!}DBZO!}D%oO!}Dp\!}D2\!th5p!}D5p!}D^]!}D2]!}D~!}D+YfXfW!}D3I!#4:&!z{1Y!z{%Y!z{1!x1$S2q!z{/!y9$}!#3f&!z{:[!z{'r!zN&r!z{@Z!z{1q!z{1!ty2Z!ty%Z!ty1[!ty%s!ty/!yU$}!zG'!ty:\!ty't!tL&t!ty@[!ty1s!ty-Q29f^!|tG]O!|tm^!|t2^!{25u!|tB^O!|t%uO!|tp`!|t2`!th5v!|t5v!|t^a!|t2a!|t~!|t+]f\f[!#FC421f\!zg%\!zg1!~i$!zd/!x|$}!#3%&!zd:_!zd'w!z7&w!zd@^!zd1!tJ'!s=,!|i,!tS%!xr$}!yd'!tS:`!tS'x!s~&x!tS@_!tS9_!tS0Q29fb!|CGaO!|Cmb!|C2b!zY5y!|CBbO!|C%yO!|Cpd!|C2d!th5z!|C5z!|C^e!|C2e!|C~!|C+af`f_!|C+!zA%`O!zA$`!zA+!z>'1}!~8':!s2&Q1Fg01>2S2{Q!s%/!#ng$!$Il%2|O1S2}O!#eB0|!sr&24!s2&Q2OQ2P!t3+!sU+!{g7d!{g'~!{:&~!{g@c!{g9c!{g4f!{gGeO!{gmf!{g2f!y}430!{gBfO!{g$3!sh$!{gmh!{g2h!th51!{g4!s9$!{g[i!{g2i!{g~!{g+efdfc!{g%!#z<%0!{W0c!{W-cO1Q!{-6d!{--d!{-/d!{-Dg!{-&3!z>$4Q32!{-@f!{-9f!{-1!t;;h!t;'3!t;&3!t;@g!t;9!s=,!|A%j!|AGiO!|Amj!|A2j!zW54!|ABjO!|A%4O!|Apl!|A2l!th55!|A55!|A^m!|A2m!|A~!|A+ifhfg!#BG+!z%7j!z%'6!z%&6!z%@j!z%9j!z%/!sY2k!sY9!s=/9fn!zZGmO!zZmn!zZ2n!xp57!zZBnO!zZ%7O!zZpp!zZ2p!th58!zZ58!zZ^q!zZ2q!zZ~!zZ+mflfk!#@^+!yG-m!yG9n!s=,1wQ23fpO!$<C&nO!$<C$Q29fr!y`GqO!y`mr!y`2r!wv59!y`BrO!y`%9O!y`pt!y`2t!th5:!y`5:!y`^u!y`2u!y`~!y`+qfpfo!y`&^Q23!vm$!y/%q!y/&g01>WftfjO!#>O-!v@'24!s2&!#4p'1!w,$xf!ux$yfwf1O2S3;Q23!uP%5!zR$0f4O1Q20fzO1O3S3<!#R&&}!$]M&y!s?%!$T<'6f5O1Q26!sX'>!s?'!$^y$21f{!s?%!$SE'If7!#Rr$|!s?%@!u6-Rf8O!tg$A!s8$!s5$Q1Rf}O1O2O2S3BQ1<!yP%p+01B!x8'li252s!$bB$5S3CO1S3DQ1pQ14f:p+01@f9O3S3EQ1XQ14Q3Cf:O1!s?-Fg01@8!s>$!s<'4!t93mQ!$dl%Q!$dg&Q14Q1cf:!{s$S3G!sw+!t5%g01ARS3HQ3GQ1nO2S3I!tA-Jg01BmQ1nQ!s_,4g01DMQ1nQ1o!tD%!sY+g01Ejg01GXS3KQ1xQ!s~&FQ1GQ2{!s+&!#Lq%G!s5$|!#Lw+!s$+2S3LO1S3M!w<$y!tG'2S3N!s8$wQ23Q!sI%OQ2>O2S3P!s?$!x]'!$X}-!sd$!wa$3S3QQ2=Q!$X_&S3RO2S3SO2S3TO2S3Ug01H3S3Vf:Q3Lf8g01IQS3Wg01IkS3Xg01JMS3YO1g01K[S3Z!$Z&$Q15Q3XQ3YO1Q3Z!th$Q!sB&3eQ3W!$Ay$M:S3[!sW,16Q3[!sR&[!sR0!u1%g01NTS3\!sX%S3]!s]+!uP%3\!sc$O2Q3]!sa-0!t0020!t0%!s=&3eS3^!t_+OoS3_!t_1_!t_&_!u33QIS3`!sR1`!sR&`!sR3RcS3a!sR1a!sR&a!u_9T<S3b!u_'c!u_3b!u_+c!sa5UUS3d!sa'e!sa3d!sa+e!sa5VnS3f!sa'g!sa3f!sa+g!uS/XHS3h!uS1h!uS&!s=%3eg01YaS3i!#LT%~O!#5D&OQ2PO2S3j!#MU'!z[+!sF'!#M1%p+01!$QF$2!zj%!$P3%!#Du%!sl$kg01ZIS3lg01ZeS3m!sa,BO1f1O3!~_%i262HapB0126Q3kQ3l!sm'O!sX0!t;0!sR$!u8$2QO2S3nQ!u++2Q!t},!|O$o!tq/S3p!t3&!t_%2Q!tX,!tR%S3q!tU1R!tF1S3rg01[IS3sg01[iS3t!}#$\US3uQ!s3&]5S3vQ16!s3%SS3w!s3'^1S3xg01^US3y!s;'_@S3z!#6#$g01__S3{g01`?S3|Q!sL&Q!sG'Q!sB%cS3}!xa%aNS3~Q16!#6@$40g01b1S41Q40O4Q1XO7Q!sm9Q!sh$Q!sX%XS42g01c?!yJ$!sv$2PO!s9$bQ1KO1O3S43!sw&O7g01d@!s{,{O2S44g01dbf0f2!zM$@Q1f!zD&@g01eTf0f2O2Q1fO3dg01f!#>h$Of1O3O4S45i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9!#;:,OO2Q3oO2f0i2:7__arith!sL$:i2;6__sat9!s6$;i2<7!s6$10!s7$<i2=!s7&1!s7$=i2>!s7&2!s7$>!#>[-!#7~$4!#M-%46!#>[%eO?Q3KQ3NQ3Tf7!s1$PQ3S!s/$OQ2>g01f_S47!#7`$6Q!#5=&Q1E!}c01E!}c%!s=&!~7-h?S48!sR048!sR%!s=&3eO6g01iYS49!sq$!~9$!x6$4f0!$l#$4:!{J$3f<Q!$l>$f4O6O4!tu$QQ3RQ!sa%26!sa'!t8$f0!#:L/!$\w%!sp&j!#:o%f3O6!se'1!tH+!#@@%f!$lZ%4;!|X'0123!sU'0!s|&!t?/!$V?/!sF+!$VB'!tK&i!#90%f5O!$o<&f2O6O4!s$%Q1wQ3MQ3UO2e!x3$xQ3IO1S4<!s@$!#=D${Q1nQ3IQ1|!$o{$!v6$!sb%1~Q1n!#?w+3!#l^'!st$!sl37!t'&=!st=4=!#@m,!#;H'I!uQ&Q!$oq-!t5+1xg01j7S4>Q3JO1S4?O!$s-%g01kLS4@!s>&Ag01laS4B!s6&CO2!ti,4?O1S4DQ4?Q1|Q4C!tj$!s-$!tk,DQ4AQ4C!tj/4!$iF3Q4BQ14Q3HQ1cf!$xp$!#Bw$4E!wm$f:O3S4FO1S4GO!$k,2!uK&3!tp$!#;6&1nO2Q1;!#85%!s8$!%$X%!s9/:Q1`!s%%g01n6S4HQ1FQ1!}D$IQ1R!zX+Q4HQ25!#:C0!s:&2I!s:-g01nSS4Jf0O1O2f!#KG&3f|Q18f}O!tB0Q4HQ!t5+@!t54@!t56!s:+JQ18!t1$0O2!#:S%!tk-Q!#<]1B!#<]9C!#<]5!#:g-!sL%D!#<H-!#<BAD!#<B6nQ3pQ3qQ3rp-0p-!#[f$!s%3g01olS4KQ3tg020LS4Lg0218S4M!sD$21aS4N!s1%2JS4OQ16Q4IO2g0233S4P!sA%3\S4QQ!s%-g024;S4RO1O1S4SO1S4TO1S4UO1S4VO2S4WO3Q!t3$Q!t-$Q!t%%!#52$XQ!t#$Q4UO2S4Y!sP3!sE+TO2S4Z!sE,!s<%QQ!tF$2S4[!s9'RO2S4\O3S4]O3O3O3g024ZS4^O2Q3sQ3tO1O3Q!#>3'25FS4_!s`$_!uW%5dS4`Q16f4O2S4af2!s@%Q!s;%6O2f7Q!#>e%O4O4f1!sF0!uK$bf3!s;07!s[3O4Q!#?C'26BS4c!#>%8x!#?/826fS4d!sB7f9O6!#>w?g027JS4e!y&$HO2S4fQ41Q!s7&!#Mg&!$c:%4g!v{%h!#?$,27mS4i!#X>$!u,;!#@G?!t8$!#t]&2S4jg028OS4k!sA,!tF'l!#AA&!t?e!uK'2S4mQ!t:+4gO2S4n!t5Kx!tLV0!v}$!t1'S4oQ!x$::O6!u`ag0296S4p!tE$!s+,g029YS4qQ!#DQ'4IO2S4rQ4hO3Q!s?/!}I%sQ4nO3!sA+4sQ4l!s6$!#F/%F!#yc+S4tO2S4uO3!y[-!t+$v!vr3!vDA!u'3!tJ'rQ4f!tX0m!th2j!s6%!tP'!tE'O8!s$'Q44Q45!#Et$!#Eh$!#E_$i2?4__x1pB012?i2@4__x!#9D$@i2A4__x!#Ad$Ai2B4__x!#]S$Bi2C4__x5!s4$Ci2D4__x6!s4$Di2E4__x7!s4$Ei2F4__p!t0%Fi2G4__p!t0%G!#7N=Q1wf7Q1:f0f!$yS%5Q16f3f7!#=g&f3f6!$O/,f7O2!%&Z$!#;A2f9!#:}&f8!#;1+f:!s2%tO2f7!s]85!sQ+6!s]-7!s],8!#:r0!s+812?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf!#QC$}p+01F!#xF%S4!#^c,!#R5%I!sG'!#=q$!$r-$!s0&f6Q2I!%&e$}!s,%!s]$f7f8f;fQf5O>!#K&$!#Jx$!#Jm$!#Jb$!#JW$i2H2HP!s2$H!#?47!#IF%!#?1&!s5%!#?-,!s7'S4xQ4JQ1n!#?-&e!su&!s>&7Q4E!#]1$!sC/!t:1Q4G!t;0!s6&!t<-!s8-!sz%>Q4F!#^2&!t#,;!s<$!s6$i2I3PW!#M_$IO:Q29p!#`v$=Q1oQ3J!#K]$!s>1!#i+'!#aB53FO5!sX$i2J2H!%Hx$Ji2K2E!%G~$Ki2L2Ep!s2$Li2M2Eo!s2$Mi2N2Eb!s2$Ni2O3Ew!s3%Oi2P4HCm'!s4$Pi2Q3HR!s3%Qi2R3HC!s3%Ri2S2r!s2%Si2T2s!s2%T!#ft0!#fk+3<Q3=Q3>Q3?Q3@Q3B!uZ8!#do$3E!$$,+!s+V12S!s+$T!#nk/vO!#nk1@!#S{$f0O2S4y!#S}$!sX0w!sX1f0O3!sI$!sO4y!sO629f{!uQ'!#pR1f!#p8`{!zT$!s60!#nN14z!#p8A{O1Q1VQ4zO!#p8o}!th'!s6,!th3{!#p83!s9$!#p8Z~!t@'!s6,!#p8~!#p8$zfyfx!#p8$i2U2Cf!z+$Uf1!y16x!y11S4|Q1fO3Q49g02:<S4}!w[&!y#%=!y#-@!wP-!y0Iz!y02z!wF5~!y0Bz!y0&~!y0q|!y02|!th450!y04!s9$!y0[}!y02}!y0gS51Q1sO4i2V1x!sa$VS52Q14fyfxfwO3S53O5Q!xC'!~b&f0O3i2W1!#f2$WQ1<!xZ%fzQ1PQ52Q53fwQ53g02;T!sA$2!%Vy%1!s~&5!uX0w!uH%y!uX'!s6,!vr34!#EZ$<nQ1R!zI%!y;&g02=PS55Q24!sA3Q1:!s2&!s@&O2!tF&!sL/O3!s;&yO!#43&O2S56Q1@Q!s}+z!xk0:!s2&!s@&O!$Ab1@!#^5%R!sJ%!~&6S5!#Ai%57!sM&!#C&$!s7%!~k&O2f!#zU$R!#5<$!xx'!#l,'!s]$S58!#VF-!sJ&!#VC0!sv'!#9T-S59!#VC5@!#VC4S5:!#VF;@O!#VF3S5;!#VI-!#Ed%!#S:%!#S8&!#R6/2O2S5<f1!#R9+S5=!#R8&!#NkXfQ42Q4m!#ME&5>!#Ob`!#N<$f!su+?!#KV+x!#OJN5?!u-E!t70@O7S5A!s[H!uc,B!#L#$!#Ky:!xD$?!s+$!}@%!#gL$f!yb$C!#J'%!s3$D!{=/!wm%EQ1:f2!s2%F!zp$f2f3O2S5G!#IC3!#I1'f0Q1S!#\e%!#H;%BO1f5fdO4!#GlBX1H!ty$X!#5t$:!{m&!{{&O2Q58Q59Q5:Q!z61!#M-+!z93!yrE5B!#TrY5?!#TE:4O6S5H!#R#-!yOS5BO7Q5@!xJM!s+$F!#P-,:!xS%Q1wQ5D!w{%I!xP&5EQ5GO2Q5F!x4=!#My$!$6Y$!x=,!$6=$!xB'!s?,f5f>O5!xLA!xG,i2Y1bn200212Y!#5~%11000!s'$i2Z2b!#K0$Z!s+$Y!zW00O2S5J!uV$!#86'!zY%0!#83+2!#?R$!#nL$2O1S5KQ1@Q!#GT0f!#@k'5L!#GJ5f!$E3$S5M!#G@$g02>4S5N!w#'wQ1!#;x+!#?s+f2!#@19p!#oB&V!%h?$!#@31S5O!sY$!#@6Df!$=V3f!$=UJf9!#>|@S5P!#?#54!u1$p+01@f~O3S5QO1g02>NS5!%+q$X!$1R$g02?fS5!y'$A!wo%T!tJ%!ur&f6O2S5UO2!sr$!uS&~!uP&~!sF%!uN+!s6+S5V!#el$Q23Q5TO1S5WO2i2[2ck!u?$[O2i2\3Ccp!zt$\!#FO0f3!xU+X!#FB$1U!#te$!y#/U!#;V&!xw1U!#4m&0O3Q!xjHVf!$<u8!vc$Dp+01C!sz%3S5YO1Q!va/!vY%D!vY%Z!sR/!uu+Z!x,+[!}s$12J!ue,!yz,f!zn$ABS5[!u&9Vf8!tb&!t1%!s`%3S5\O2!tb6C!tb%]!sR/O3S5^!te&]O1S5_!th'g02A\Q48Q4>!t3&!sZ%p!w&$3S5`O1!yY$C8Q16Q2GQ4@Q!s;%Q1aQ4B!s3&f7O4O2S5aQ3K!u427Q5`!tx8BQ5aO2S5b!t@/O3S5c!ty&bO1Q3W!sr+5cO2g02DM!tu+BQ5bf>f0!#}O'p!#qd&S5d!$4M'!s;-eQ5dO8O4!#N@%J!wU5dO3Q!wP;W!u8&5\O3Q!vo$!vg,Q48!t6&!ux3!s\+`O3!u|8!s`+O2S5f!wE1g!v0%h!v-$fO1Q11Q1xf0O1Q23!$@D$!#xf%!#Lf$OO3S5i!s;'1p!#=s&!%[;+19!#[x%14f!x_$Fp+01E!&-h%p+0!#jg$Q13Q14f5p+01G!sM$!sH%!$B2,6!#FP'!s2$!$&U%S5j!$B52p+01Lf!sS$!$B58<O1O3S5k!s?&!$B5'p+01NO1!#{1+!$B5&p+01O!s?/!$B5&p+01P!s?/!$B5&p+01Q!s?%wQ!$A~1p+01R!#:+%!#[y$V!#8//!$Aj0Tf9!$]3-!s+V!#\+,!z=$2:!~e$S5lQ!#NC,p+01JO1Q!%x#,!s91!#4f26!#>s&!#<b'p+01K!#<e1!$9s$5mO!$1}%Q5K!tL&n!{t+!%qB$d!vd&0Q14f=!w9$!wW%3!z|%f=Q4!%kb%!sC/!v7$12J!#80$i2]3H!#8=%]i2^2c!$2X$^!#Wx$i2_4TAIL!s4$_i2`3HL!vA%`i2a3HW!s3%a!s+$Hi2b1!#gy$bi2c3HW!#h@$ci2d3HCm!s3$di2e2H!#hS$ep!|o$16!s%Gg02EnS5o!$B6'!sE4G=S5pQ5p!sh95o!s%&!s8+3YQ1xg02HXS5qfSfR!%=+$fN!%Hn$fJ!%U$$fFfE!%_}$fA!%g{$f=!%pO$f9!%yI$!&+M$!&:7%TO1S5r!~o$qfT!s}i!s{%s!}O+Q5q!%3w$!t'eOT!#4F't!#4F-2K!#4F1!~Y%7Q5qfV!tKi!tI%8O3S5u!#5K'Q5qfW!t0iOTS5vp+02Mp+02L!#6A+2O!#6A+Q5qfX!t@iOTS5wp+02N!tC$!#772Q5q!%-V$!t:e!x~%!$zi%5x!#8%'y!#8%52S!#8%=Q5qf_f^!$~H$fZ!tn_OTS5!$ST$5{!#8w52U!#8w92V!#8w92W!#8w92X!#8w<2Y!#8w-2]!#8w<2[!#8ws!#fu,Q5q!voc!x_'!|5%!#nv-fO3S5|!#:'12QO1!y|&\!tIi!y|%}!#:y&!t/$5}!#:uG2R!#:u0Q5q!yzgf;f:OT!#;h$~O2Q!#;Z,Q5zO1S60!#;^$3W!#;^$Q5!tI$`!{KiOTS61Q48Q61!#<D%2V!{A%3!#E>%J!s+$\!s+$]!#<7&012U!s+$_!s+$`!s+$!#g1$!#ZC$!#vw$c!s+$d!s+$ei2f;is_self_bl!#N\$fi2g6is_wa!&KK$gi2h7is_ba!#N}%hi2i7is_sane!s7$ii2j8is_code!sZ%ji2k7is_wor!sZ%ki2l7is_len!sH%li2m7is_next!s7$mi2n7is_hav!s|%ni2o8is_ndis!sI%oi2p!sZ$len!s7$pi2q!sI$cod!s[%qi2r;is_distbit!t:%ri2s:!tK%!s:+si2t!sO'!sd+ti2u!sO&!s:+ui2v8is_extr!vl%vi2w9is_offse!th%wi2x9!s_%gt!#{d$xi2y!vU$!t@'yi2z!uW$ol!wD%zi2{=is_window!wF+{i2|9!s=+!s9$|i2}8is_w!vL+}i2~!s8$!vM+~i30!s8$siz!s8$30i31!s8$!tQ'31i32!tQ$ea!tQ$32i338is_total!s8$3i34!x:$he!x]%34i357is_dmax!s7$5i368is_flag!s~%6i37;!x&&dic!tq$37i38!xr$rap!s7$8i39!xr$a!x>%39i3:7is_m!w2&3:!#AUln011240101T113:13913813713613513413313213113012~12}12|12{12z12y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12ffwf>fjf}f|f{!tn$8f6f3f0O!$gT$0Q5`Q5g!#3B%=Q1XO2S6!#HS$!#Ox$XO3S63Q3Wp-1Q1=O2S64Q15!s4%Q1=O3S65Q65Q6!#Hf+p!#N]'p!#O+$!#Pg+G!#Pg%G!#Ho&!#OO'3g02J9S66!#Sa+!#QM+p+01H!s},O3S67O3S68Q68!#Qu5H!t4&H!t4'!s],9!t7%WS6:Q10!t:'i3;1wpB113;S6;!tP+6;f!uF'I!tQ,O3S6<O1i3<1f!y>$<!tQ+O2S6=Q6=Q3WQ6;Q6!vN$>O6Q!t<0Q6=Q67Q69f0O6O6i3=2H1!sp$=i3>2H0!s2$!#cx,pB2!s0:Q5heQ4!$L/$Q5ff>Q5e!#GW,fO1!#Vj,3eQ5d!#@4&E!#Ti%E!sD-!#WC$!#UQ,!sS&48!sS%!s@,3e!$R\$!tr$J!{D$Y!#a$%1!tl+J!#eV%!#^7C!#^~+Q1V!&L$$!#ce26?!wO&@f~f}O3S6@!#^<7!$-V$6A!sL%!#^6&6AO1S6B!#^9+!tb;5OQ5Q!t#3T!tF&!sv&5W!#YV'!uP;!#f@;B!uY%!$}K6S6C!#C>/!#f@=9!#f@39!#f@J:!#f@>S6DQ5`O5!uu01c!#[[&!vy%E!#ej+BO1!$<Q$p+01A!tz%!vJ$!tz%!xB&!$<t%!t{$!s90!wf-EO!#bv,f0!yCFC!vh%8!vh8FQ5\O1!#^M+!ssCD!ss%!#eQ7!#e=;1O2S6Gp!#e=56GO1!y2UF!tS%!&Q\6S6H!y2K=!y24=!y2K>!y2/S6I!y53!}8&!#7Y$!vU%3S6J!yF;F!yF%K!yF,FO1f;O2S6L!yI%E!yI,D!yI,D!sL%!yI/!s9+!w&-K!yI3!w&,6HQ6J!w|8Ff3!tI&!u6&!su'!#:=%f4O2O1!#eC;!x&<I!x&%>O!$2][f@!x#4@!x#KA!x#1M!x#46<!wk;I!wk%N!wk,I!xx%S6O!vH%H!wk,G!wk,G!yF&!wk-!s9&S6PO2S6Q!wq-N!wq,f5!#hY2!vr<H!vr%=!{v8R!vuK?!vu4?!vuK@!#6&>Q67!vr;Hf5O2S6S!vr,H!}=%S6T!#?v%!vr,F!vr,F!sL'U!vu/!s<+VO2S6WO3O3S6XO3S6Y!v{$SO1Q49!#Al6Q6!{;%p!#A3&ZO3!w>,!wI,!s-$!s4'f0!s61!vz?A!vz4A!vz,f0O2!vy<C!vy/f0O2g02K4S6[!$8F$2S6\g02LLQ1=!&uO$S6]i3?2w'i3@2rcn10112V00032012W13?1013?2013@13?Q6\Q6]!sLD!{y:6O2S6^Q!{h,!{4%S6_!$nM%W!w8B!xM0]Q6UO1S6`O2Q6VO2O3S6a!wPI1bQ6M!vg$!uFI!to116Q6UQ16!#@o/!t{&g02MdS6b!u'$^p!~F2!tA%P!$:N$cQ6^!u<$OO1!#7&$!t6,!$pj&6T!t6:Q!t116Q!sx'f0!sr5!#sN3!#s<1JO!#s<@Lp+01K!#s<,!&-G%!#s<+M!sM$!sH$!#rq8R!#an-!#r[8T!#r[:U!#r[:V!#r[:W!#r[=XO!#r[-\!#5F/!#r[0Z!#`bm!#rM4PO!#rM3!s9,!#rMH!&'N$2Q5m!#]U'!{c+!$Gm/<!#8A$2O!$%97f<!wE$p+01S!x1%!#=v/f<fB!}g%!sI+!#=s'f=!#3y$!za>5Sf>fDO2S6c!wz$!{u,U!#7I+UO1f4!#;=0!s9+S6d!{C&c!#5@%>!sA,e!{R$!#31/e!t5%6d!tw%i3A3HCkpB113Ai3B3CRC!s3$!#sV$\!s+$]!#tV-!s+$_!s+$`p!#t@,!s+$b!s+$c!s+$dp!#t#'H!#@g&!s%C!#sz;Q!#suR5rQ5sQ!#pw1Q!~%1!#or/vp+02S!#e#$!#n}+U!~&,Q!#n0$T!sN$!xx%!#ls7Y!~'0!#kg7[!#kg:\!#kg:]!#kg:^!#kg=_!~'/2c!~'=2a!~'o!#jM3WO1Q!#iS,!s5%!#iSH!#4>&!#hR,!}{660!}w>Q5z!w:$p+02Z!}x6!sF%1J!#h4$!sM+!}|+Q61p+01K!~$$!$0S-!#=]2Q5q!%hA$!#iwdOTS6fp+01LO2!~5%Q6f!~6'!x~$!#3/'2\!#3/'2\!#3/3!s9,!uI$2pB013A!s+$BpB!#j_h!s+$f!s+$g!s+$!#f{$i!s+$j!s+$!#fT$!$cm$m!s+$!#i3$!$cg$!$cy$q!s+$!'52$!#gT$!#fe$u!s+$v!s+$!#g1$!$T|$y!s+$!'%X${!s+$|!s+$}!s+$~pB013!#]k$!#]}$!ur%3!s+$4!s+$5!s+$6!s+$7!s+$8!s+$9p!#e_~!#e_~!#e_2}fDfpp!$<s0!u'$>f<f9!tk$=Q1]Q6TO1g02O<S6gQ6T!$8T&!#=&0FO1!#Jx+!#=,'!s<0!#MG2hO!$qM&=Q6hO3S6ieS6jQ6i!%+Z/!&ax$6k!%+]2!t6%!%+]4IO!$UC46l!$UC5J!$UC56m!$UC;JO!$UC46n!%+f4!$tA/4KQ3tQ4L!%&P&W!%&Y0SO2S6oQ4\O3S6pO3Q!%&@8!$V-%5<f1!$V3%3O2S6qO4S6r!$O5Ag02PQ!s?4g02Q5!s<8YS6s!$Sx76s!$Sx&!$~:$!%AY&O6g02R9!sW7O5O6S6t!$~QZ!$~h\!$Ud'6u!$QI:!ti$vO7S6w!syBm!$W<06x!%$s[!tY:6O6S6y!$ZrG!%Du&S6z!%&I~4j!t6+!u+<7O6S6|O7S6}!$U,C!t@Dg02R]S6~!ua'mO3S7!yx'S7!%%0A70!v;0O7S72!%$G$S73!$V,MA!s+$F!s+$Gi3C4__p!#8b$C!~:65n!#?|&E!';o$:f2f1O2S7!';}$f6Q24f!%l5-!$T_$5O2S75!'3o'!#5%$^f4!s?%!%GF%7!%GF&!#B5?!$~[4!$~C%pB113Cf!$~I,LO!$~I%77!$4y'p!#QG&S78Q1:fC!#7]%L!s:%9!sa,fC!sU,f?fBfHfWO!$X$$!$]T<3D6heq_!$?q$3DO2O6Q6`Q6gQ6UQ!#87$6kQ6lQ6mQ!#6H6Q!#IB1!#6K2!%9u'QQ4V!$}B$!sA'Y!s/&6oQ!%9y&!#6Z@!s+%!$eY%!%9e+af5!%9^7!sO'!%9Y'b!sO1!%9R+!}S;!#5mr6uQ6xO7Q6|!%7Qbl!|[0!ttZ!#3><8!%6ab!%4K&h!%4E%kQ!%:Bi!#5Q$h!sr3!#3R&!%4y@!#3S9!#Go$C!#3_-!{C9!#3T,Q74O2f!~g%f6!%qY'75!'>]$!#PA$`f7f4O2f8O3!#3^%!#3W26f7O2S7:!#3W%:!#3WD!#3cB!%3@-!%34+77!#3B%!#3V-;!%t-'p+01M!s;%<!#WG%L!#RK&!#3a&!#3|&f?fBfNfWfjfrO=!#3e@!#3[,!#Y996aQ1cQ6S!#fg'Q6S!#t>+!#`y$XO3e!sfA4>Q6aO1S7=!sn,7=!snC1bQ6IQ6aO2!sB$S7>eQ7>e!#i2>>!#i23>O!#i2'S7?Q6ZO2g02S@Q7?!#jh04O6Q6RQ67O1f1O6Q6Yef0!$%D&!#O9&f1f0O2n20!#HV$1012!#H_%!t1$X!s+$[!sL7!#f`$!w7$!#P#%!zD$@Q5X!$ZiH6@!#\Y11cQ6A!#nL+@O1!%<V$f~!v:&}!v7&}!s@'!v5&!s6+O3O3S7@O3Q!$%|+Q48f~O1g02TZ!$h|%g02U<S7A!#K0%!s;$3Q5MO2Q1Cf5!$iH$7BQ1@Q!sK+6Q!%Tf'@Q1B!#Z]$d!#Y@$!uT75YO3S7C!#l&8D!$,z%D!{i%D!uk,D!$%\'+01C!#`k+B!#`k+B!sI'!#`k+!s9+!#W,+7DO1S7E!~9$!$fl+6f7!$Ow$7F!uA+Q1f!uB'!%^%%O!w|>!#|K$!#z6$!tr$O3S7GO3S7H!ub9E!ub&E!ub%I!ub,E!%;=$!ub%D!ub,C!ub,C!sI'!ub,!s9+!ub-IO1S7J!x`&^!u='!vo'!uD5!tz57If0!tWB!$Hq$!tX1!yA&K!t\+!tT+!vk+!wz'!tTI!v9,O2S7L!t_3f0O2Q!t=@a!t=K!t'5!ua,!%@-$!t25!#{Z0!{D57D!w<,!{%7!v&'O2!tw,O2O3S7M!}q%NQ7E!#pnC!':p&!#:5$!#pn4!$:^&O!#pn&!''s%!#pn+!$;,$!#pn=N!#pnDP!#pn:Q!#pn:R!#pn:S!#pn=TO!#pn-X!w5$!#pn8V!#pn~!#=5$!#pn0!s9,!#pnHMO!#pn,4;!v$$!#p?+Pp+0!#6a$!#3C%f<Q48!'[S&!'[\%!sO$!yi,O!t$&O!yi-!#xM$3O3i3E2C!uM$3!$c?$!#nTcDQ16!s%H!#nT~+02MO!#nTAOp+02N!#nT,QO!#nT2P!sN$!#nT=U!#nTDW!#nT:X!#nT:Y!#nT:Z!#nT=[!{i/2_!{i=2]!#nT~2S!#nT0S!#nTM!}|'5~!{a&2!w+&Xf0!#c7%}!wB$25!#ID'26f2O!&-X/!vD$!'IS-Q5qfcfb!#m[f!$gR'!w},4!#6f1!$fD,d!tEiOTp+02\f4!zi-^!zi/q!&P`$!t:e!t8%]f5!t8%!#L}$a!$vF%!s5&Rf7!s5%!{P%`Q1a!&7T&8!s?$!#L+,2`!wQ'!#g:$1!#5p&!s5%I!%y}0`Q21!'f8$I!'jn%!xD/c!sq'!#Nf'}!#5M&:!s2&!&S/6!'dW$24!s2&!%@$+!'_Y$!sU$!~55i!$gXAsfr!&=C$fn!&D,$fj!&Ki$ff!wROO!$,U-!&<Z+D!#386fE!#356fF!#326fG!#3/9!'Gq$!#3+&33!#3+<31!$gCn!%HH,?O!$e{&!v[b!{/'OTO1S7OO2!t+'7O!#3uDf!%v$&!$eu,p!t`iO!#4u&!#=S,Q5q!yHifOOTS7Pp+02jfB!#>F,Q7PQ48Q7!'D-%S!s0&!sO$!#P#%BQ1Rf!#E-&!'_4&!xN$!#>:6_i3F3RHO!sE$Fi3G2RB!s2$Gi3H3RPL!s3$Hi3I2R!s2%Ii3J2RP!s2$Ji3K3RNH!s3$Ki3L2R!s2%Li3M2RN!s2$Mp!#?92ci3N3HWF!sE$Ni3O3Hb8!s3$Oi3P2HR!s2$!uu$VQ!#>^7!s%&!}|%g02U_S7Q!#y359!#9G&Q7Q!$ye59!#9\2Q7Q!$y15!&AK12kO!#9q4t!#34h!#9q4Q7Q!$xA59S7R!#:1<u!t]i!#8w$mQ7!$1K-oO!#:2/v!t;i!t9%nQ7Q!$yf59!#:G/Q7Q!$xx5!#9i-1RQ7Q!$#?4!sJ'!#:q+Q7Q!$t659S7SO1!sl$SO!#;2131O!#;20Q7Q!$sX5!#;G0Q7Q!$r>5!t\2!sq%!$%L3O9S7TO1!sl$TO!#;u134O!#;u3Q7Q!$zS59O1S7U!tb%7U!#<15Q7Q!$rg59S7VO1S7!'Wo%7W!#<H'Q7VO!#<I<3:!#<I@p!#Y-0p+!%=G/f~!$i5%z!%Zt$!y{O!#<[8Q7Q!#AB4!wH$!#<p3Q7Q!#Ao4!sQ1!#=,&Q7Q!#BD4!sQ1!#=B&Q7Q!#Bq4!sQ'!#=W3Q7!#CI5!yG%!#=l'D!#=l=B!#=lxQ7Q!$154!yq%X!#<L$!x2i!#3/&!#>2$YO2Q7XQ7Y!#>-DQ7Q!#ID5!vV'!#>C+!z-n!tz%!#>L-!$}&'!$:6&!{Nxf`OTS7ZQ48Q7!'4l%S!s0&p+03;!#>L$Q7Q!#Iv59S7[!vL$!'4X$1a!s0&!$:B'EpB!$:61_!s>$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s\$!$:Z-c!s>$N!s+$O!s+$Pi3Q6ir_r!$zb$3Qi3R6ir_ou!s6%Ri3S5ir_in!s5$Si3T7ir!$zn'3Ti3U7ir!$zn'3Ui3V7ir_lef!sh%Vi3W6ir_p!sx&Wi3X!sX$!$zR%3Xi3Y7ir!$~C'3Y!#?'6!$98+9113Y13X13W13V13U13T13S13R13Qp+02Jp!$KS%2Bf9f7f6p+02=p+0!#T_$5p+0!#^?$mp+01ip+01bp+01af4!t:$!#nI$!wF5!$>V~!$>V~!$>V~!$>V~!$>V~yf@fl!~_,>f=f:f8f1O!#Jh&5YQ7MO3Q62Q63Q64Q!$|^16<!#ml/I!#ml%!'nS%S!s2+p!$fJ3Rp!$>/&!$f@+!#J>$Q!$|u<!{:$!#gM&S7\O3S7]Q7]!#oJ8J!t\&J!t\-J!t\'I!t\,H!t\&H!t\-!#Qn$3S7^O3Q6:Q!$}/8K!tc,O3O!y^%<Q!$|t$!$|i87\Q7^!$|i$!sT$=!s+$!$|]H7N!$|]&DQ7Df@!%T>/!+1#%!#I~&7DO1!s@-!$|N'!$n:&!#Cw,E!sS%!s@,!$|{1!sS/48!sS%!s@,!$|{$!#uK/!#wt&W8!#mf,1O6!#v'/!sK+YS7_!#nB,!sN'!#s,+OO2Q7_!#o%,1O6f9f1!v`%!$L$$3!+Z2%2X:Q7FO!%^C-dO!#xa&v!s90@Q1@p-0f0Q3lg02XSS7`!%#2,000i3Z1!#7C$Zg02Y0Q1df0O6Q7`g02YLQ!#s>F!#vT-:O2S7a!#vWB!&8|$!#vW/!s9$S7b!#rY,f0O!&Yo$X!u{3i3[1nn10212Y12101021113Z1113[f2!yd&Yi3\2r!#~g$\!%&%%\!uu&1!%&%1\!sX%!%&%E5L!$pa9!%xn$!$TJ:!$p[H4!$&S3!$Re$B!$p[D5!$p[>!%~w74!#AD$!$U~3!#oj$|f0O2S7!$_Q&|O1f2O2O2f{!u1&z!u-&z!s@'!u+&!s6+!#{m,cO!$yB,!w'GX!w';}!w'%3!w'^!'123f!'11Jf6!w'RS7dQ14!#EN$O3S7e!w18}!w1%f!t7&}O1f3!w1$|!u7&{!u4&{!s@'!u2&!s6+!w1-f!w1,Q29f~!v4'!&1,07dQ1kO4Q1sQ7e!'1x0!$gb8BQ7BO!$yD,6?!w5K7!w547!w5K8!{:S6@O1Q!$0U'!uE@1C!$0$$2O1Q!%o}6!%3m3!#<b'A!$G=$gQ!%oQ+!%o%-7gO1!#{{%C!wC9!tW4!'2j46CQ6DO!&1e9Q1sQ5`!w|'!uW>8!s~5F!w}K!'+&3f!'+%Jf;!w}S!%2k$!w27Cf3O2!#9Y+C!%uc'!$']$!#9V&A!#9V+A!sI'!#9V+!s9+O!%,e1D!%,e%!$yc,!#3}7!vk$:Q!&9Y?!#;H%Q1Vf:O!#4K\!+]$3f!+]#J!$=X&!#4KMh!td'!z^%jQ!+gl'VS7iQ7G!&8C/p!#FT$=f0!$yG%WS7j!''_/FQ7hQ!s_$!$6J3f5O2Q7aO2S7k!wA$Q7bO3S7lf!wE4!u[%!+lf$!tj+h!tj0mQ7lO5Q!tM&1!tM+1>Q!sB$Q7kQ7lQ!+ih2Q!tJ-5!%Xg&SQ7kO!$5z%1S7nQ!&#03Q1S!u@,Ff6O2Q6L!xy%!&Gh<!sY-Hf8O2S7oQ6TO2S7pO1S7q!sb/!vz%!+B::f1Q1e!&C;0!yg$s!#K^0f9O2Q6OO2S7rp!$~K'S7sO5O3i3]4ClenpB113]!&CY2!tz-G!&Tn$!}#'G!z?'!v@-t!%|U%<!tx%!tK$!tp$!t_$7p!y>%6WO3S7uQ1dQ7ug02YkS7!#Et$dQ7u!$=I$!#JS'[Q1=Q7uO2S7w!z02J!z00!$8{&8!#:L&xQ7rO!&on%!ul+!&oV%f0Q7rQ1|!u?&!$eX,!&oQ%f0!vG,!#Jv'p!%8}&!&t$2HO!#lq-!v3$2!$9W/xQ!xJ%x!t],!u~$2S7y!#^|%23!sJ&z!#p8$p!$8d%25O2S7{O2S7|!#:U%!#p1$6WO1S7}!&vw/!$gj$7~O3S80!u-0H!u-7!&q50S81O2S82O2S83O2Q3V!uz%7pf}Q3W!'2?,p!#P>+!'2V/7p!sE0!#Ma'3[!sX0!s8$!sS&[!sS4!'2;&!sY+S84!s^+!sC'!sd$O2Q84!'2X-!sY-5!ut+!vu%8!sF/3eS87!tj'_!tj4_!tj&_!u?5`!sS4`!sS&`!sS5a!sS4a!sS&a!ul;b!u9-8!ul3b!ul+8!s_4d!s_-9!s_3d!s_+9!s_4f!s_-:!s_3f!s_+:!uN-h!uN4h!uN&h!uN-!$^7E!$mY?YQ!$m@>!$l~,73!$d#XpB!$cw91wQ5IQ1:!$P1$S8!+gQ$f5Q24f!&#~$S8<O!$cp,4O2S8=!#5v$!$W?,3!s?%>!#qk$8>!$W?>!$cjF77Q78Q!$c5;!$c3$!'-C$!$VLA!tu,7q!#sY%q!',~+S8?Q3KQ7yQ8!#4m$!sP$6V!uU/6UO2S8@!#4@+1`Q6V!s=$!$X`/!#4@$8AO3S8B!se,!$Ft'O2S8C!s>-I!s>-D!t+0!$GO+!sK-Q!#5B$E!#6C%!wD,}!sn-FQ4wO2S8G!sF-|!sF-H!$3x$!t,+!$uc,!sH$O2S8IO2S8JO2S8K!sl$6!u&-L!ue,!+Yz&8L!xc&L!'W}/S8MQ!'WM$8A!y_&N!wD$~!s4&OO2S8PO2S8QO2S8!s:$SO2S8TO2S8!w:$VO2!|jdZQ4]!|jH!$d;QwQ6y!$b|D!$pW,!&H%:!&MQ,!$cQE!$dV$!$p]%8WO!&qM-!~zw!,+^'!~\$3O2S8Xf6O2Q5E!yv'`!~\%!~Lb;!~L4!$b6&fBfWfr!~LJ3KQ8@Q8V!$nKM!&L}T!&KqQH!$l5%v!$hP-1!&KzOB!$h44wQ1wf2Q8;O2!#P-$!#72&1f!}}$Y!wW-!&Ky1!wE%f0Q7;!xG&CO2!$f3/B!&KpD213DS8Z!w8$BQ8!$r]D!yp-!}`6g02[G!s-%\0!s-&Q!'#B%Q4[O3Q4\!}~4S8[!$rS74af2!&Y3,8\!'+|+bf3!$r4-!xYZ4o!$qLe!~&+j!$oZ%!&}sV8WQ!$|R%j!&}\'k!&}G0!$oF_!&|<5wQ8=f!$9z+1`f1f3O2!,8?,1`Q1`!&XV%8]!${Q$!#`\$!$+P4!$nTC!$nN%!${9'7<!zg-!#3--WfjO8p!#3+JCQ8T!zrAQ!~{6!%0z$1O2S8^!&Y+C!#8%+5?!wMCS8!%2/$JQ5D!v:/S8`f0!#>P%LO1ffO2!uYLDQ8S!uYB8_Q!t/%I!t/'b!t/NEQ8R!~VQ!}g4!}R$6q!}@\!#;{F!|f+!#=IF!sw@8W!|l$!%/r'8a!su+8a!|z\!|t5wQ8Xf4!|q12O2f3!|q+8]f4!|ZN!|T4!#SR-!$wr$8b!xt,!z/-Wf^O7!y$LKQ8Q!s/$GQ8J!s/$FQ4w!y:H!|y3!|oE!&bSS3!%$7/!}KE!wd%S8c!wg'wQ5Jf1O2!}[2!w%%S8d!w+2fWO3!vYH!#46S!v;F!%92Es!#9gPfQ41!':1&}O2!#9Y'!vcA!sa$:Q1:f!$XW$!vW/f0!vK-I!#4$H!'Si$8HQ8I!#53BcQ!wY$!#Lb'L!#Lb1!%5+$8eO2!sG,fV!wzg!#E5u5HQ5>!z}/>!&imYwf2Q5CO2Q24!#3]$!#DV:f0!#PR/!'dQ$8e!vJ04!wyI!w{&MQ8PfL!s1$NQ8O!{^w6z!v@+6z!#<dDf!{4$4f0!%0c$8<!#<k0gf0Q7<fN!#;[I!zNBfQ!sw$8bfM!{RK!s$3!#U/,a!#dG$8h!#Z'/R!s<&iO2S8j!#VV/8hQ8iO2Q8A!$N?-21!sX&k!sn/2I!s<&l!s<&!sk+kQ!s:$7~!sk&!#W2/!s[&m!#KW$8m!$Nv6!sI%!+[H%8n!}H&8m!#gt&Q8Q!s1'!s$%eQ7yeS8oQ3KQ7|Q82!s/$zQ7{Q47Q7oQ7pf3Q!#d7'8!#d:$o!$4~4!#`X-1E!#`X$1E!sQ1f!#bk+48!sI%48!sI'O6S8pfC!{4&0Q81fqfp!wb/!#io$!#ib%{Q18Q7p!#Yh,!#Yb+!'^S'!#iE$Q6WO3Q81!uj,!'ZQ$H!'xe$D!,Z'$!t+37!#fq%qQ7pQ8nQ8m!s~+8q!s~-!v7+!$ZG06Q!#l=7!'`n&4>Q7uO1S8!#mt'Q4@!s9&sQ4B!s1&t!xN&!t^$8rO1S8uQ8rQ1|Q8t!uj$!s-$!th,uQ8sQ8t!#n-,!s]$!tk24BQ7s!&if$!'^687uO1e!#p0%IQ1=Q7wO3eQ1rQ!#pW%g02\o!s3'O6!sQ/!#zU-dQ1q!s\%O1!,aN0!t1$O3eO:pB013]!tk$@Q7t!$8x%!#r\0gQ1sQ7uQ1fQ7uQ!#rG%fQ7uO3fAQ7pQ6WQ8?Q8oQ8pQ!#k\'!#_d,!wm'm!s;-!#i;+6!sN37}!s;-!sN,1!sv4k!s;-!sN,I!sN4l!s;-3e!#YB%1:Q6U!#N0%!sT%8Z!#YT~!#YTQ6uQ5H!#YT2!%P%C!%Tl,!#Y~fQ5D!#Hm%!#5M$Yf1!#YtH79!#YmV!|X%8j!t:$i!wb/O2S8veQ8veO;!{U;f!{U<S8w!{X3!$>%83!$OO$Y!t1&!$/v'!+7w27n!#}L:7l!'Kc%!$&Y1!s?$S8xg02^MS8!%$j$!sE%>Q1i!sH&7!~'+!tI$8x!sq3!$7I'h!$7I+GO5Q8y!tp'=!sB%!s@&7!$H5%Ai3^4STEP!s4$^!%A0&1!u6%!%AVB1!sL,!%AV,^!vJ$!$Ry%Q29fz!vM1!$5$:Q5!+HIByO1Q1VQ5!+HId56Q!'=F/!sr1S8!+Z=48!+Z=W!'>40!s6/!t@1!$5SR!$7x'3O5O3S8{eQ8{!y%4!'Ml,51!u1%S8|!s`,!y5$2!sW'PQ8|!s@&!y5&2U!#8O%4|!#8O0fz!#8L%53Q1fQ53!#8L+53O3f3fyfwfofkf6!#}X'!'C&%!#8S&fw!s5-26!s511!s51I!s5'!'@F&!s5&!'@C,!'Bz$!'@C1!t@$!#kn0!%i{1fz!'oZI!'2c&!#5;,6!#I2d!#^p-A!#PfF5J!#6|$!#za$!t`3?f0Q!'D;$f_!#H>BO;!}Q+8wQ53!#5\,2U!$L_9U!#5\$!s+$_!s+$`pB!$ac&2d!%Mt<i3_3RN!$b2$_i3`3RN!$bu$`!%NPBi3a3RI!$br$a!%N}F!$d0&!sRC!#4s6!sr4H!sLHI!sLHJ!sLHK!sLHL!sLHM!sL=i3b7HR_copypB213!$b},3N!wZEc3HM!w-%c!wZHP!sLG2e!yW?d2HW!ty$d!z7$aQ29f6!#9O0!#<v+!&n},!&Vx$!+Moi!%6?%!s6/!#902}!#:bA6!#:b$8}O!'VSo8!th'!s6,!th3~!#:r4~!#:rV3O!%GB/!s6-!#:rd!tZ&!'\]9t!#Az&!xj&g02_mS90Q1tO1O3!$jp$!$k6,3!$k0$1i3e1!{B%!sI%0i3f2w!$i[$fg02aGQ18Q90O2eo").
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
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeA4 ()) [] "#&txp%1p%2p%3p%4p%5p%6p'2p'3g0000g001FS10g002gg004@S11g005YS12g0072S13f2f1f0O3O1g008HS14g008bS15g009@S16f!sB$2bdS17O3g00<0S18g00<LS19Q13f4f3f2O3O1Q19f5O1O2g00=dS1:Q!tL$?FS1;f6g00?fQ10Q10f0i201spB0120O2!sM%A:S1<Q1;Q1;g00BQS1=g00C1S1>Q1;!to$DES1?g00DcS1@g00E@S1Ag00E^S1Bf0!sJ$G8S1Cg00GVS1DQ!s%=g00H;S1EO1O1S1FO1S1GO1S1HO1S1IO1S1J!sA%KO1!s/%L!uO$H`S1MO2O1Q!t|,2d;S1NQ1CQ!se%OO1S1P!sD$<Q15!sJ%eTS1Q!s4$!u\,Z<S1R!uu%[PS1Sf0g00VWS1Tf1O1O2!v@&1S1U!st';!s%$=Q!v4,McS1V!wm&fiS1Wf1!s>$PU!t3%QkS1XO2S1Yn010!s#$20000!te%h>S1ZpB0000O4!s-'i214hold!tN$1!s>,Q!sj01!sj$!uF/]mS1[g00:YS1\O1!t0%_mS1]!t01S1^!s1$120Q13f5f4f3O3S1_f5Q1_g00cM!y@'!sL%!sI&5f2Q12Q1_!uW$dgS1`!vp$6f6O1Q!zs$eCS1ag00e^S1bf7O1Q!s5$g7S1cf6f5O2S1d!s:%hPS1ef0f7g00igS1ff5!s~$k@S1g!{0$4!sO%lYS1hf0!se$3Q14!t8%n0S1i!t0%M!s=-oJS1j!t^%MO3pB1!uf$kO2!s$%i221z!uK$2f3Q17f2O6Q1aQ1b!sZ%aQ1cf5f4O2!s2$eQ17f6Q1ff4O1Q1gf4!te&Q1hQ17!sP$!tJ&Q1i!tE+!s8'jf5!tW0!tT'!t@&!v=%Q!v/$!ua$10bS1l!s>%!sh%AQ1B!s6%LO2!sp$g012=S1mQ1g!t>%CQ!|I%nO2!t4'!sv$!v/%12YS1o!vy%141S1p!s=%5DS1qf6O1O2O3Q!v?'g016_S1rf9!{W:Q1?Q1@!tf&8!tf-!}I/Q!}41Q!}/1Q!|\<Q1Vf!s,$!|R$Q!|@6Q!|;5!|3F^Q13f8f7f6O3O5O3f0Q1bf9!x^+9f8!vR&aQ1lf:!wE2:!wE/Q!w@%!sc$nO2S1s!w;4Q1o!v9%p!s3$qf9!w+'!y>':!y+&S1t!yA,9O!yA5!to&:f9!to/;!to2;!to6:!to&!tl89!tl/:!tl3;!tl+u!tl,!u%,v!to,Q1rf=!y@G<O!y@u?O!y@z<f;f:!y@,cf<f;!wE/>!wE2>!wE6=!wE?<!wE/=!wE3>O!#3K2=O!y03!t[,?!t[2?!t[6>!t[?=!t[/>!t[3?!t[4>!t[2Q1rfA!xrG@O!xruCO!xrz@f?f>!xr,!w1$A!w12A!w16@!w1?@!w1/A!w13B!w14A!w14!ss-A!ss/B!ss3C!ss4B!ss0Q1rfE!w|GD!w|vG!w|{DfCfB!w|,!vI'C!vI/D!vI3F!vI4E!vI0f9Q1cfFfE!wG&8Q1Mg00XcS1wfFO1!s=1JoS1x!s=-4!#?}$XFS1yQ!sW%Q!sG,!#<{%88S1zfGO1O2S1{O3!sw+Q1j!t1419RS1|!t12Q1y!sR&Q!sB,!ui'!t#&}!t#$g01:kS1~Q1f!sU%g!sq-5!t6/<BS20!s:$zfHO1f0O3S2!sP$mQ2!#?_$KO1S2!#B7%31ipB112!u4%mQ1{g01=US23!sQ$DQ!#Id%24!s6$IO1S25O2S26!sy%1}Q26!#AX&!s$,Q1rfJ!zhGI!zhvL!zh{IfHfG!zh,!xZ%wfH!xZ0Q1xfI!xU5w!ua%!sB+!xU%zfJ!xU$27!yV2I!sz2|!sz7!sM$!sB-!yQ'!sz&8!sz&!yL$!sP$g!sl-!yL,Q!yG+K!yG'9!yG&9Q!y?%!y:027Q!xm'28!xm:!v'-J!v'7J!v'%J!v'1K!u/%:!v'2J!v'4!sz6!sM$!sB-!v''!sz&;!v'/!sP$g!sl-!v'7L!v''<!ub&<!v'8:!v',;!v'6Q1rfN!{pGM!{pvP!{p{MfLfK!{p3xfL!xY7!uO$xfM!xY1N!w]%=!xY2M!xY4M!xY7!sz$|!sz1q!sz'>!xY/!sP$g!sl-!xY7O!xY'?!x8&?!xY8=!xY,>!xY8!uo1N!uo%N!uo1O!ts%@!uo2N!uo4N!uo7!sz$|!sz1q!sz'A!uo/!sP$g!sl-!uo7P!uo'B!uN&B!uo8@!uo,A!uo4Q1rfR!{HGQ!{HvT!{H{QfPfO!#?|2!xE$!|c$xfP!xE1QO!#@0%!xB-Q!xB4Q!xB7!v6$!sB+!xB'R!xB%C!xB/!sP$g!sl-!xB7S!xB'D!wy&D!xB7!u/+!t6$!xN,C!xN6!uI-R!uI4R!uI7R!uI%R!uI1S!uI%E!uI/!sP$g!sl-!uI7T!uI'F!tt&F!uI@S!uI1E!uI2Q1rfV!zoGU!zovX!zo{UfTfS!#792jfT!ww4U!ww7!ua$!sB+!ww'V!ww%G!ww/!sP$g!sl-!ww7W!ww'H!wJ&H!ww@V!ww1G!ww4!u5-V!u57V!u5%V!u51W!u5%I!u5/!sP$g!sl-!u57X!u5'J!t`&J!u5@W!u51I!u50Q1rfZ!z+GY!z+v\!z+{YfXfW!z+3|fX!wc7!uO$|fY!wc1Z!wc%K!wc/!sP$g!sP'!wc:[!wc'L!w6&L!wc@Z!wc1K!wc2!ty1Z!ty%Z!ty1[!ty%M!ty/!sP$g!sP'!ty:\!ty'N!tL&N!ty@[!ty1M!ty-Q1rf^!y\G]!y\v`!y\{]f\f[!#<S5j!zw%|f\!wO1]O!#<S+!wL$!ud$g!s>%!wL<_!wL'O!vw&O!wL@^!wL0!tJ+!s=,!yQ-!tS$^!tS%^!tS@`!tS'P!tS&P!tS@_!tS9_!tS0Q1rfb!y'Ga!y'vd!y'{af`f_!y',!w%$!z@$gf`!w%+!#8_'gfa!s;%8!s2&Q1Cg01>2S2QQ!s%/!#Wo$!#z7%2RO1S2SO!#9S0f!sr'm!s2&Q23Q24!t3+!sU+!xO7d!xO'T!xO&T!xO@c!xO9c!xO4f!xOGe!xOvh!xO{efdfc!xO%!#`;%0!x?0c!x?-cO1Q!wn6d!wn-d!wn/d!wnDg!wn'U!wn&U!wn@f!wn9f!wn2!t;:h!t;'V!t;&V!t;@g!t;9!s=,!y%%j!y%Gi!y%vl!y%{ifhfg!~R,!vi7j!vi'W!vi&W!vi@j!vi9j!vi0!sY1k!sY9!s=/rfn!wBGm!wBvp!wB{mflfk!wB,!v/-m!v/9n!s=-aQ1l!ti%!#=S$!uu$pO!#pr4oO!#pr-Q1rfr!vhGq!vhvt!vh{qfpfo!vh&^Q1lfr!v72s!v76r!v70g01>WS2XftfjO!#5J+g00LHS2Yft!#5O&!s2%!{0+0Q11Q1b!uK%cfwf1O2S2ZQ1lf3!tS,i!$/8$ifzO1O3S2[!tR&4!tR&S2\!sQ'o!$/+$o!sQ']!s?'!$0v%jf{!s?%^!s?'|!$-q$|f|!s?%_!u1$yg01n6S2`Q1CQ1JO1S2aQ1xf8!y[%`Q1nQ1g!s5%O2Q1yQ2`Q!sI%}!sI1}!#8%&S2bQ1:!xI%p+01BQ1[Q!$5R%Q!$5M&Q13f:p+01@f9O3S2cQ1XQ13g01ARS2df:Q1\O2S2e!sJ-fg01BmQ1\!s`,4g01DMQ1\Q1]!t:%!sX+g02iWg01GXS2gQ1bQ!s|%CQ2Q!$;8%!#?b+!s5%R!#?h+!s$+2S2hO1S2i!xZ$c!tF'2S2j!s8$aQ1lQ!sI%kQ1sO2S2l!s<$!wm'!$+E-!sd$!vE$3S2mQ1tQ!$+#&S2!xM$oO2S2pO2S2qg01H3S2rf:Q2hf8g01IQS2sg01IkS2tg01JMS2uO1g01K[S2v!$,J$Q14Q2tQ2uO1Q2v!th$Q!sB&3eQ2s!#ur$M:S2w!sW,15Q2w!sR&w!sR0!u1%g01NTS2x!sX%S2y!s]+!uP%2x!sc$O2Q2y!sa-i!t001i!t0%!s=&3eS2z!t_+OoS2{!t_1{!t_&{!u33QIS2|!sR1|!sR&|!sR3RcS2}!sR1}!sR&}!u_9T<S2~!u_&30!u_3~!u_'30!sa5UUS31!sa'2!sa231!sa+2!sa5VnS33!sa'4!sa33!sa+4!uS/XHS35!uS035!uS%!s=&3eQ2Xf:!$6H'!#=H$Y!zn%3!#9-%36!#4T%eO?Q2gQ2jQ2pf7!s1$lQ2o!s/$kQ1sg01f_S37!zP%6Q!x,'Q!$75$!u',B!xW&B!wT3h?S38!u#18!u#&!s=%3eO6f4O4!tB$mQ2ng01iYS39!s~$of~O1!s0$4Q15f0!|f0!$+%%!$?,%j!}1&f3O6Q!se&j!se+!$6A%f!$#x-!s_%!sR'i!sy&!t<0!$$^-!sF+!sg2fi!{G&f5O6Q!$98$f2O6O4!s$%Q1aQ2iQ2qO2e!wZ$bQ2eO1S3:!s@$!#3[$eQ1\Q2eQ1f!#3E$gf9!$@q-\!#5j'Q2n!#6r$!st&!sl36!t'&;!st=3;!st,!}_,e!uQ&Q!$9P-!t5+1bg01j7S3<Q2fO1S3=O!$=M%g01kL!s;&>g01laS3?!s6&@!zD&!tf$3=O1S3AQ3=Q1fQ3@!tg$!s-$!th,AQ3>Q3@!tg/3!$6u&!wO+Q3?Q13Q2df;!#9%$3B!wb$f:O3S3CO1S3DO!$7Q2!u@&2!th$!}B+\O2Q19p+01B!xh&!$Gq%!s9/8Q1y!s%&!#;P&!z=+!#;S'!zO,!s:+|!s:-g01nSS3Ef0O1O2f!$LD&2f|Q17f}O6!t5<@!t54@!t56!s:'3EQ17!t1$0!tC$YaS3F!#NH$!u&,1m!~t$4O2S3G!#OL'!ui&!sF,3!s^,C!t,%!{]'!#D_$8!sl,Hg01ZIS3Ig01ZeS3J!sa,DO1f1!}\$000i242Ha!uq$4Q3HQ3I!sm'3!sX0!t;0!sR$!u;$25O2S3KQ!u++25!t},6!tn1S3L!t0&!t\%25!tU,!tO%S3M!tR16!tC1S3Np-!#L[$!s%3g01olS3Og01[iS3Pg020LS3Qg0218S3R!sI$233S3S!s1&\S3TQ!s%'g024;S3UO1O1S3VO1S3WO1S3XO2S3YQ!sf'1aS3Z!s1%2JS3[!tJ$nO2S3\Q!t#$Q3WO2S3]O3!sZ%!s<'TQ!t&$2!s6'UO2S3^O3O3O3g024ZS3_!y5$[IS3`Q3PO1O3g01\US3a!s5$g025FS3b!se$b!tR%5dS3cQ15f4O2f2!s=%Q!s8%6O2S3df7g01]5S3eQ15O1O4O4f1Q!sk-!sT&!x4$ff7Q!sO+f3!sG07O2!sD/O4O4g01]SS3g!s9$g026BS3hg01^US3i!s;&1_@S3!#T9$;g01__S3kg01`?S3lQ!sL&Q!sG'Q!sB%cS3m!uU%96S3n!s1&YS3o!xU%aNS3!#>G$aO2S3qg027JS3r!wR$EO2S3sO3S3tQ!sW$Q!sR%!wk%uQ!sM&!$6r%2S3vO3O3S3wg01b1S3xQ!t@$!sb'q!sW&2QQ1FO1S3yO2O3!sD'!su-!#F?%!$7o$3zO1S3{O2S3|!t,%}O4Q1XO7g027mS3~!#M~$3h!uz7Q!v99Q!v4$!t^-!u7%40g028OS41!sA,3z!sA%2!tD&Q!t?Ag01^1S43!t[V!vz%MO2S44Q3xQ3|!u_,6fS45!sc7f9O6!tcD!tGBn!s+-}!wV,42O3O3!tf'C!#cZ+S46O2S47O3!tu$!w}%FO2S48!vC4!tGLw!tG-0O3S49O3Q!t2'!t#+O8!s$%g01d@!t%,kO2S4:g01dbf0f2Q2sQ1=g00]MS4;!#Bz%=g01eTf0f2O2Q4;O3dg01f@!w;%f1O3O4S4<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#;C$9i2:4__x!#CH$:i2;4__x!#U2$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__p!t0%?!#7X:!#<N%2`Q2af0O2S4=!#</$f!#RE0f4O2S4>!sB&5O2S4?O2S4@!#F?&f3f!$=q-f7O2!$Um$!#=V2f7!#=:&f8!#=F+f9!s2$46O2f6!s]/4@!sG&!yQ$A!sJ'7!#:t0!s+2128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!#xe%gp+01F!#fD%!#>}%!$EX$!s0+x!s0&f6Q1|!$MF$!$Mj%xf@O1f7f8fQf5O<i2@7__arith!x]$@i2A6__sat1!s6$Ai2B!s6%2!s6$Bi2C!s6%3!s6$Ci2D!s6%4!s6$Di2E2HP!s2$E!#AI7!#Jj%!#W&':!#AC1!s7'S4BQ3EQ1\!#AC&e!su&!s>&6Q3B!#UE$!sC/!t:1Q3D!t;0!s6&!t<-!s8,!sz&<Q3C!#VF&!t#,9!s<$!s6$i2F3PW0!uX$FO:Q1rp!#Y#$;Q1]Q2f!#M%$:i2G2Hm!{9$Gi2H2El!s2$Hi2I2Ep!s2$Ii2J2Eo!s2$Ji2K2Hb!s2$Ki2L3Ew!s3%Li2M4HCm'!s4$Mi2N3HR!s3%Ni2O3HC!s3%Oi2P2r!s2%Pi2Q2s!s2%Q!#]_0!#]V+2[Q2\Q2]Q2^Q2_Q2b!u@0!#`u'!#[M52c!#m~+!s+V12P!s+$Q!#bt/vO!#bt1=!#59$f!#T~&=!sU0w!sU1f0O3!sI$!sO4y!sO&S4C!#9p%D!sU'rf{!ub1!#cY'f!#dDh}O!#dDyzfyfxO3S4EO5O3i2R2Cf!vr$Rf1!uz6x!vK1S4FQ4;O3Q39g02:<S4G!u%&!uj5;!us\|!us[S4HQ1^O4i2S1x!s;$SQ13fyfxfwO3S4IO5Q!u$+!x2%f0O3i2T1!#K_$Tg02kFfxQ1Ofyfwfk!#KC%1gfw!#G{$!#MJ+fxO!#MG4fyO!#MD4!#KQ-1gfz!#M+-!tE$!#L~8fzO!#L{5KQ3LQ3MQ3NQ!#I5%Q!#I-%!#G[&Q!#GP%Q!#BGV!#B<%!#@e$OO2S4J!#@E'!s^@J!s^-C!$ya/!#AQ,!$yA%O1S4LO!#Dc&O7Q4:Q4<!#?<$!#?0$!#?#$!#]]+1O!#;v%OQ!s`$2f!#6E$@!#9a$!#9W$!#9M$!#9C$O6g02lhS4Mg02>4S4NQ11!s%$aQ14!xt,N!sy$EO2S4Og02>NS4!{$%X!|<'0O3S4QO3!#>7%c!s9$2S4RQ1ag02mBS4Sfx!s:%T!u$'OQ1g!#UF$S4UQ4M!#Wg&!s;$!yS'!#n3&!s9$y!s[$nO2S4VO2S4WO!#W`%!#V,%PO2Q!u;:!u0$K4S4XQ1;Q4Q!$0d&!tq$Q!tc&!t8,O!#@]&Q1x!s8%MO3O2S4Y!t=1O2Q4MQ!vW@13f{fzfyO3S4ZO2S4[Q!v]/{fz!v]%\!v]-z!vI%]!tj$S!vl'^!s5$!vI8y!vI$!v/P[Q!v&&\!v&+!t>%^Q!u\3Q1rf|!#4;0!#4qe~!#4qZQ!$~W'SQ4Z!#xU%!wJC|f{fz!x2%_!wG0|f{!wG%`!wG-{!w8%a!wG&!wV&b!wG=z!wGT!th+}f|f{O3S4cO2S4d!tk0}f|!tk%e!tk-|!t\%f!tk&!tz&g!tk={!tk:Q1rf~!xFs!#_-%!xIfcO5O3S4hf0!v\=p+01@f~f}!xI%i!v\/!sB'!v_$j!v_-~!vP%k!v_&}!s5%l!v_=}!v_4!t]>A!tF&!t`%m!t`3!sE&1O3S4n!tc,!s<'2S4o!tf&~!s5%pQ!#6/-1O1!#3{$!tr+!w+$gf~!#6+,1O1Q4V!t|/rp+01C!xZwE!xZg!v9%B!v>,!$#{$S4q!$A]$!w-7C!sY,!w1%r!w13!sH%f3O3S4s!w11C!#R#$t!w1%!sN%!s8$u!w404!w44!%00$p!#g3%3!$#v,!w71!t7'D!#S'$v!t7,C!s8%w!t705!t745!t7+C!t7-5!t70!xF&G!xFwI!xFmFp+01E!v+$!xF'xf0!v?&Ff7O2S4y!v?,Ff8O2S4z!v?08!v?48O!#TC,!v?+8!v?2!s{'Gf9O2S4{!s{09!s{49!s{+G!s{-9!s{-!w:&K!w:wM!w:mJ!x2$p+01H!w:'|f0!v'&If;O2S4}!v'0<!v'4<!v'+J!v'-<!v'0!sg-=!sg4=!sg+K!sg-=!sg+!vj&O!vjwQ!vjmN!wb$p+01L!vj'~!#[t%!uo$?!uo4@!uo+N!uo-@!uo-!$2,,R!uikT!uifS50!ul&Qp+01P!wf$O3S51!#6V+!s@%fAO3S52f=g02n]!sN$fAf5O3S5!#6g$!v'%!%+2%o!so%1O!sB/!%+k%j!sB7|!sB%|!sB5g030<S54!sG$54!sG-!sD&1TS55!sD%5!sD+!~q'S56!tl0B!tl+PO1O3S57!to0B!to+P!to4B!to+!sB254!sB$!tj%P!tj,Q55!s?%5!s?+!tc'8!{r&T!xxhU!xx^!xS&Sp+01RfCO3S59!$WW0o!%0>$!vS$R!vS%:!vS0E!vS+S!vS4E!vS+S!vS4E!vS+S!vS1E!vS+S!vS/;!tD0F!tD+T!tc%<!tG0F!tG+T!tG4F!tG+T!tG1F!tG+T!tG'S5=!wr&X!wrhY!wreWp+01VfGO3S5>!wr1jfH!v5+V!v5%?!v50I!v5+W!v54I!v5+W!v51I!v5+W!v5,@!s~0J!s~+X!s~4J!s~+X!s~1J!s~+!s?$!#8p'\!w0h]!w0e[p+01Z!$~I-!uf'L!uf+Z!uf4M!uf+[!uf1M!uf+!s?$O2g032k!uh$fNfB!sQ+!#lS1!${&$!#lS'NO!#lS1!s7'!$/U4\!s`0!s8+!$/U1!s:&O3Q39Q!#cF-!w<8!wEKa!wESS5A!#:8/B!wK&_p+01^fOO3S5C!#c6/!t5$!#c9%!s\$TS5DQ1:!u0%p+01`Q1QQ5BQ5CQ1ffOO1Q5Cg034J!t#1!uo3!uH%RQ10Q1Sf0Q1TQ1ffPO1O1S5E!#SW%0S5FO1S5!#H^1!v/<!$h5$!so-H!v7BS5I!v/0JQ!uv$!uY&;!uY+5GQ!sB$!#=I$Q5F!uS$O1!vV-Kg01@8!sA'!s?'4g035fQ!#8K$_!u\&O!$I-%5L!t|&!s7$S5M!s\&Q37!sU%5Lf[!$F%'!tA&!#_/+iQ5!|2$!s@+!$C:+B!sS4B!sS&B!sS438!sS338!sS%!s@,3eO6g02AB!sr$5Q!#PP-!w6'Q13!u^&`Q5EO2S5N!se$fPO3S5OO2!#P\-g02?fS5PQ5Nf0O2S5Q!sR+O3S5RO3i2U2ck!w_$Ug02A\Q38Q3<!wE$L!w>+O1O1Q3O!#@5$7PS5S!vn+!s=%Q5Sg038a!z['1nO2O1Q3`Q15O1O3O3O2S5TQ2s!#`X+!tu,Q5PQ5LQ5TO2!tA,3O2O4O6Q4N!v+'a!v/0!zT/Q5NO1Q!zF75!|9$RO3Q1lQ5QO!$<Q&U!#]x%!t$D!w2%a!yj&Q!yj'U!wZ+!s9$S5V!{j63Q5U!wp$fQO3S5W!ul6U!w^%X!sM+!#UF$lQ5X!tz,!#3$%b!}VJaO1Q!t^8!}J/Q1^Q5W!$`W0!uzAc!uz&S!uz'Y!uz+!s9$!uw9Y!u0$fSO3!ut6Y!ut%Z!sJ,!ut'!$wV+!tcAd!tc&T!tc'[!tc+T!tc=[!uF$fT!tc8[f!so$\!sJ,!tc'\O!#7S&f!wQJe!t\+UO!#97D!#=F$!uP&e!uP&!s_$!|#%dfU!#=W-!v6?f!sd&V!v6']!tX+V!v6=]!tG$fV!v68]f3!tU%!sG%!v3'P!t@&g!t@&W!t@%f4!~`%!#:-6!vD3h!tj+X!tj8S5!$|A1Z!#9E/_!vS,h!tS&X!um'`!ti$fXO3S5a!#<b3j!#<b/!#:+/iQ5^Q5_Q5a!uy-`f5O2S5b!s{-cf1!s^2!tl$Q5!$]_%Q!sT&g039Ag03:]fXQ1MO!#|f$S5dO3S5eg03<9Q!t#-faQ5bQ5dQ2!tw$h!sB&^Q2s!$Zu,!v[&!#9I$!$[4,5b!sE0!#9{'2w!sX0!$[5$!sS%w!sS4!$Zq&!sY+S5fO!$XU1x!sd$O2Q5f!$[6-!t431i!t4%!s@,3eS5g!td'{!td4{!td&{!u95|!sS4|!sS&|!sS5}!sS4}!sS&}!uf;~!uf-h!uf3~!uf+h!s_331!s_-i!s_231!s_+i!s_43!s_-j!s_33!s_+j!#?3,5!uN335!uN%!s@,3eg03=Y!|d-!$[?,5bO1S5kO2Q1mQ5k!$[?+g03?!u?$gfXfPO3f0Q!wn$g03@Og03A!$Mq&gQ5dO1S5lQ1nO2eQ!$P^-f!uB%mQ!$PV1!$uv$!$PV4!u?$!$Nf15n!$&;1p+01i!$&>4S5o!$PA;iO!$&D3S5p!$&G-!$>V/3OQ3PQ3Q!$N$'[GS5q!s1%\0S5r!s1&QS5s!$Fy%!$Ma&V!#K<$^O3Q3_O2!$'F&O3!$'H+!$L7,2O2!$Lp2!$'f$f3!sH&3O2!$Lm$!$L[+!$+&'!$F&WsQ41Q3v!$&v%S5t!$FyB!$,8]!$Iy&4!%TA$5u!$,=&!$HY95!$HY/5tO8O8!$+f:!xc$8!s+$9!s+$:!s+$?S5v!$Cj04Q15f0f!#R1&8Q1Mf3!#:5$!sC&2f3!$9g3!$Ap6?S5w!$A[-k!$A[%S5x!s8-!#\E$!s0%f]O1fHfvO6!$-H,!$-B/i2V!$@o$!uS%V!~R'o!|d$!ss&!$>4$Q5mQ5nQ5oQ!zy1Q5vQ!tg$!tU1j!s0,!tU$D!tU?!tK1j!tK&j!tK\|!s0,!tK$@!tKM|!tK&|!tKE!$IC8!}t$g03A[Q3^!}|+Q3Z!s+$[!zR$aO2S5y!}^&!sE/\!$Xr,XO1!~+%!sG$!~_$Q!~Z$Q5sQ1!%\:$3YO3!sb&5yQ3]!#AF$!~\&!~^?!~L02!s<1ff6!$XJ,!s2-!$Y#4!sg&6!s6'df4!sU0!#3@m!$P{-t!$Vt53y!~D%z!uv%!sF12QQ3{!sF%{!sF$41!sx1!$X1'vO3Q49O3S5|!sk,5u!vu$!$V@G!u=A5{Q41Q!#49+!sr_!$:o$5z!srJ!#6H\40!#68A8!$Wk0!x6F!x0-44!wx%xQ5!$Y$&!$U}&!#6|Q;!s+$<!s+$=!#76$!$Sw9!~J%!$R8$!$Sp&4!|@$4?O!#a//f1!$Rz'2!#`w+f!#jb$!#b>%f6!&1X$8Q1Of!%-e&8Q1Mf5!$T,/!$Tg&!$F%$!$U+,5O2Q4A!#?b2!#8bE!$ST4?!#5c%|!%F&,!#5g-!#5{+x!s0,f]O1f>f@fMfvO;!#6#B8!$Q</5!%;b$!uO%5l!uO0!t3&f!sH-!#Bx,!#Cq$;!#Lr%i!y@$!#Mq'!$NY55eO5O3e!$QM'!sX2!#L]%!sJ+!#Rt3!#N|%!#Vy0aO5g02^MS5}!sV'!sP3!sN&7O6i2W3HC!#]=$Wi2X4STEP!s4$Xf1f0O2n20!#P@&12!s/&i2Y1H!sK$Y!s+$U!sQ+1!sQ,12S!sQ$Z1e!w,$Z!uZ&`!uZ1!#Qq;_O1Q5M!#YbFK!v?>G!s+$I!sV%S5~!sY&CO5S60Q!v@0GQ5~!sC&7O6!t|/60!t-6!#ip,5A!u}$1S61!t-,!t'$5!sW'QQ61!t',i2[3PH!$ZQ$[i2\2_!vm%\i2]3El!$_A$]!wG21!wG,!wB%i2^3E!$_n%^!sSE_3Eo!sS%_!sS?212Y!us&!%hb1!#psYSO!#ps]52!xK&i2`3Hb!u6%`i2a3Hn!s3%a!upEb3HP!sS%b!sSEc3HR!sS%c!sSEd2EQ!s2$d!{i2!sR6e2r!s~%e!sR7!|=%!sR%f0O1!$H5;_!$H5&`!$H5'!$E+$b!$H54!sj;d!sj'e!sj+!$D'$g!sj2Q!$Ac84i!sg'j!sg+!$A3$l!sg+!sY3m!sY'n!sY+!$?~$!$?u$!$?M'!$MA0!s8$M!#}w&Q!$=U24r!s|'s!s|+!$<q$u!s|,4!s|44!s|11aQ!$<>%w!s\,5!s\45!s\-Q4xf0Q!$9[%z!s\,8!s\48!s\/1aQ!$9$%!$8U'!sT1!&@\&O2Q!$6]$}!sT,<!sT4<!sT,!sL+=!sL4!%'W'!$3k$m!$3h%!sL2@!sL&g03B!#t^$!$3R+50Q51Q52f=Q53Q!$/V$57Q58Q12Q59O1f0Q5:Q!$&]$5<Q5=!s?$>!s?%?Q5@g03Ckp+01Zp+01Yp+01XfJp+01TfBf5f1!%25&7!s+$ef0p+01[Q1fp!$%H&g!s0&O4Q1ef1p!#~D$f!#|V$gfLO1O4!#?A&012!%H%%!tB$O!%Ds/!s9+!%Dv0!t7+!&9~-2g!sj&[!sj5[!sj/S6!#Z\%!t^%!sj+fWQ62!%-e&!s`'\!s`+!#C@$!$a6%!%4p$2O1Q4;!%5~'RQ1Mf0O6!sO/Q1M!$aS&63!$aS$1`Q1=Q6!$e,$=p-0f0g02XSS64Q3Ii2f1bn0112f!#6z&!t,$Zg02Y0S65Q4;!t3$64g02YLS66!uD&N!uD&f0O!$mi$Y!s+$Ri2g2F!sk%g!#7Y%\!&O_$!v}$!x#&X!x#+X!x#&!sG&[Q1ffK!x$%K!x$,e!%2%%Z!#z9$VO6O!#G5$\!s+$^!#?z<!#68$!s+$_!sL?212YO9i2h3Hh!#75$h!s+$`!#8;B!s+$b!sLHc!sLHd!sLH!#8{Gn21!sD'2!s/$!s'$i2i1o!uh$i!#BO6PQ1;Q4H!#AQ%67!#<_$4I!#@I%;!sN,67!s@&7O!$x`$R!zK&4Fg00\mS68O3!#kr'fzQ1Y!sW%Q1XQ4Ig02Yk!sB$XQ4IO3g02TZQ!$lO%g02U<S69!|k&!s<%3S6:Q4DO2!$j3+z!|{-2!{Q$9!}F/f{!~/1!|:&f1O1Q!tl%!sR-~!sR/!$kO/!sH'|!~91;!}3,4;!sx&f!yT%R!s+$Z!&`V$2X:Q6;O!$lC,68!tO+`!s9/!}\,Q3IQ64!}R7Q65Q68!}M&Q66!#4-2!&J8-3!}V/0!}V$j1n!s1$jf0O1i2k1rn10212f12k00021012Z1112jf2O!#Eb$fi2l2r!|4%lQ6:f4fzfxfpflf7!#nA'!$jA$f6f0O1!s;'o!$k_%!s5&j!s51|!s5%g03EJ!s7$8g03F8!s1,mO3!$4=/x!#Mu/!s5%O2O4!#O0%gQ1rfz!{41!#Mt54I!#Dj%!v0%!w%&1020101f0!uj&R!up'm4TAIL!s4$mi2n3HL!v#%ni2o3Hb!#TK$oi2p3HC!$xx$p!}x=i2q3RNO!sM$qi2r3RNI!s3$r!#E'Ds3RIN!s3$s!sSEt3RH!t5%ti2u2RB!s2$u!s_C!#F,Dv3RPL!s3$v!sSEw2R!sR%w!sREx2R!#Pp$x!sREy3RN!#M1$y!sSEz2R!sR%z!sRE{2R!w%%{!sR=i2|7HR_copy!xw$|i2}3HW!w$%}i2~3HWF!s3$~!wnD303HM!sS$30!sSE12HR!sR$1!u@D322HC!sR$2!u@>332HWpB2133i343H!%%G$34Q1rf6!|W1!#N},!$z2,5O!%a|t8O1!$|^v_!#YJ+!uR$g03GRS6<Q!$7p%!sl$Ei351E!vV$5!s+$!#BM$ki361c!s7$!#;0$0i372w!w3$37g02aGQ17Q6<O2eo").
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
