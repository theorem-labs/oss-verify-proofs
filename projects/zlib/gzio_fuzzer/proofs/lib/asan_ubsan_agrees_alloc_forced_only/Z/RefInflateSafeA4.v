(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeA4.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 481 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Z/RefInflateSafeA4.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeA1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateSafeA4 () := KReplay.lz_vm "#$\7I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState2iw00!t-~=i!s3%_state!t9~te5icall!t1~te5iregs00C!t1p?Ref!t4'afeD4WINVK!xb~iw01I47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!uqs!tf07is_mode!t1~5EXLENC56Stdlib6ZArith6BinInt1Z2le!xI~feD3PHI!t0~feK=POST_bind_run!xT29Datatypes4unit!x<~te2gs!x7~5abind!uU=bool!uU~te2AMC!tL<negb!y{<3eq!sC=4land!u,~8is_flagsK!~D?2!sD=8positive!sKI3!t6@1!u`q;!u`&Arms8NEEDBITS!t1}4HOLD!yy~2u!|P~e;iset_length!t5q6ZIface6wrap32!wF}7hcrc_on!xP~CRC2!wJ~4aretK!#7J@!|2~8INIT!|2~rms8set!#=k~!#=k%TRA!u:}9arm_!t2v!#=Q1H5gs_eqC!#Bw66eq_!#;64!sB%3and!#Ei~afeD4CORE!t1~feD4REGS!t1~feD2MF!zE~7ir_hold!t1~7ir_bits!vE~feD2W!vE~e8is_w!u;u!t206ir_put!vE~feD6common!#Jk=t!uY~6ir_o!uYs!#=P%7arr_len!u5~9ic_outbuf!#3\~eD4POST!}H~7ir_next!#3^~ir_have!#Jo<ad!#JQ~8ic_in!|]t!uZ4lef!}h~afeD2HB!|>}get!wh=pow!#MDF!#Crq@!uv1A1;CORE!#Ijw!~;2s!t3'!v0<mul!tP~9i!#ENx!#C92;!t5'_eq!t8~feK8POST_armC:!y9~A4:HeaderArms>!#Fv'_safeK!#ES;1!uq~feK9!zt$keepK!#c;:1!#[P;6option!#GGr5ZProg3blk!{+~=is_window_!t7~!#Br&size!~s~9!uC+!u?~!u?$have!t2~!t2$!#>2~!#j%%wrap!t1~7!#7K$s!u<~!u<$or!zx~!zx$code!u=~!u=$san!#9A~feK;!#Jm$_keep!vO~!vO$heck!#Vf78!#Vf$_r!tP~3w_s!t,~3w_c!t,~3w!v;s!#Ky3rank!#Ao;>pow_pos_nonneg!#[X74True00!sj<:pow!sf&!#b[<list02I4!sj&9micromega:ZM!s1';!t#%!uy$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N1!wLB!#@l<!sF%!w@76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!t<<4kind!x28!t\34K!t\L!su77EnvRing5PExpr!vx8!sI25!sIE!t7F!|=E3Op2!#vk-!#G+9!soJ!viG5!sJF3!x@<8B!sJ&!sH6!|5-CZ!sT$Checker_sound!|;=bool01!sxA=!sx0!sR6!{E&4find!$2i}4are!$2h~SafeH=!#{K&_spec!$1i8or!$1i-!#Mn/x00K!ux~!ux$!#PJ~feH6pulled!u=~!u=%2!#DK~eK:!u=%!#fpt!uA06ir_re!t0~e5ir_in!vJ~!vJ-phi!yr~feH7HOLD!#[?~!t4$5us_eq!#[<~!#[<09hcrc_st!#Yd;x!}js!y80:iset!#Kh%!t4~icrc32_up!#jXq!#g8%5wrap8!#HO;6shift!#M{~:irset_!#vf~!t4,!#{<t!#e>3!$-$&!|}t!ww&<!$3s$_rang!#U?~feK9REGS_init!#IM;:comparison00K!sLG!#MgK4!#ED=3Pol!#KS-!$<`5!#Fq6!#LE:3!vf~feK;abind_assoc!t8~feK?!$G:+le!#b;s!#q\39WINV_regs!#Bv75False!y-4!#UQ-1!#Z{79!s_$_i!#GiC!#@[~feH7aret_eq!#5u;8eqb!#F06!tv,7reflect00!u`83not!s?,7Classes?Relation!s6&;!sk$xivity!sTEBPreOrder_R!s]&!#}$<;le_preorde!#83q!$9N5LEN!{e~feK8arm_safe".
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
    intros w0 s c r HW E HP. unfold arm_EXTRA. arun gs_eq.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    pose proof (CORE_length s HC) as HL0.

    assert (TAIL : forall s' r', CORE s' -> REGS c r' -> common s' -> is_wbits s' = is_wbits s ->
              ir_bits r' = ir_bits r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> ir_left r' = ir_left r -> 0 <= ir_have r' <= ir_have r ->
              POST w0 ((us (fun s0 => iset_length s0 0) ;; set_mode NAME ;; arm_NAME)%am (mkW s' c r'))).
    { intros s' r' HC' HR' HCm' Ewb Eb Eo Ep El Hh. aflat. arun us_eq. arun set_mode_eq.
      apply (POST_arm NAME arm_NAME _ _ _ _ arm_NAME_safe).
      - winv_split.
        + core_keep HC'. lia.
        + exact HR'.
        + split; [common_keep HCm'|]. rewrite Eb. exact Hb8.
        + rewrite Eo. exact HWF.
        + rewrite Ep, Ewb. exact HWB.
      - reflexivity.
      - phi_norm E HP. lia. }
    acase Cf.
    - aflat. arun gr_eq. cbv zeta.
      set (cp := if ir_have r <? is_length s then ir_have r else is_length s).
      assert (Hcp : 0 <= cp <= ir_have r /\ cp <= is_length s) by (subst cp; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).

      match goal with |- POST _ (abind (abind ?m _) _ ?w) =>
        assert (STEP : exists ck, m w = ARun tt (mkW (iset_length (iset_check s ck) (is_length s - cp)) c
                                                  (irset_next (irset_have r (ir_have r - cp)) (ir_next r + cp)))
                       /\ common (iset_check s ck))
      end.
      { destruct (negb (cp =? 0)) eqn:Ccp.
        - assert (CRC : exists ck, (if hcrc_on s then crc_input cp else aret tt) (mkW s c r) = ARun tt (mkW (iset_check s ck) c r)
                         /\ common (iset_check s ck)).
          { destruct (hcrc_on s) eqn:Hh.
            - eexists. split; [reflexivity|]. eapply (common_hcrc s s); [exact HCm | exact Hh | reflexivity | reflexivity | reflexivity].
            - exists (is_check s). split; [unfold aret; f_equal; destruct s; reflexivity|]. common_keep HCm. }
          destruct CRC as (ck & CRC & HCk). exists ck. split; [|exact HCk].
          unfold abind. rewrite CRC. rewrite ur_eq. cbn [w_s w_c w_r]. unfold us. cbn [w_s w_c w_r wset_s]. sacc.
          rewrite !wrap32_id by lia. destruct s; reflexivity.
        - exists (is_check s). destruct (Z.eqb_spec cp 0) as [C0|C0]; [|discriminate Ccp]. rewrite C0, !Z.sub_0_r, !Z.add_0_r.
          split; [|common_keep HCm]. unfold aret. f_equal. destruct s, r; reflexivity. }
      destruct STEP as (ck & STEP & HCk).
      aflat. eapply POST_bind_run; [exact STEP|]. cbv beta iota. aflat. arun gs_eq. acase Clen.
      + arun aret_eq. aleave.
        unfold WINV. cbn [w_s w_c w_r]. sacc. rewrite E. mred.
        split; [core_keep HC; lia|]. split; [regs_solve RIN|]. split; [split; [common_keep HCk|exact Hb8]|]. split; [exact HWF|exact HWB].
      + arun aret_eq. apply TAIL; first [ core_keep HC; lia | regs_solve RIN | common_keep HCk | sacc; first [reflexivity | lia] ].
    - arun aret_eq. apply TAIL; first [assumption | reflexivity | lia].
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
    ltac2:(KReplay.run1z (kr_t_RefInflateSafeA4 ()) [] "#&txp%1p%2p%3p%4p%5p%6p'2p'3g0000g001PS10g003;g004^S11g006AS12g007dS13f2f1f0O3O1g009DS14g009^S15g00:<S16f!sB%;_S17O3g00=@S18g00=\S19Q13f4f3f2O3O1Q19f5O1O2g00?>S1:Q!tL$@jS1;f6g00AJQ10Q10f0i201spB0120O2!sM%BhS1<Q1;Q1;g00DIS1=g00DiS1>Q1;!tS$FGS1?g00FeS1@g00GBS1Ag00G`S1Bf0!sJ$IDS1Cg00IbS1DQ!s%=g00JGS1EO1O1S1FO1S1GO1S1HO1S1IO1S1J!sA%KO1!s/%L!uO$JlS1MO2O1Q!t|-KJS1NQ1CQ!se%OO1S1P!sD$<Q15!sJ%LmS1Q!s4$!s^,NLS1R!uu%OjS1Sf0g00QQS1Tf1O1O2!v@&1S1U!st';!s%$=Q!v4,RmS1V!wm&TOS1Wf1!s2$Un!t3%WNS1XO2S1Yn010!s#$20000!sD&nS1ZpB0000O4!s-'i214hold!tN$1!s>,Q!sj01!sj$!uF/YQS1[g00[4S1\O1!s;%\US1]!t01S1^!s1$120Q13f5f4f3O3S1_f5Q1_g00^9!y@'!sL%!sI&5f2Q12Q1_!uW$_]S1`!vp$6f6O1Q!zs$`9S1ag00`TS1bf7O1Q!s5$b7S1cf6f5O2S1d!s:%cZS1ef0f7g00e;S1ff5!s~$f^S1g!{0$4!sO%hAS1hf0!se$3Q14!t8%ibS1i!t0%M!s=-kFS1j!t^%MO3pB1!uf$kO2!s$%i221z!uK$2f3Q17f2O6Q1aQ1b!sZ%aQ1cf5f4O2!s2$eQ17f6Q1ff4O1Q1gf4!te&Q1hQ17!sP$!tJ&Q1i!tE+!s8'jf5!tW0!tT'!t@&!v=%Q!v/$!ua%lhS1l!s>%!sh%AQ1B!s6%LO2!sp$g00nMS1mQ1g!t>%CQ!|I%nO2!t4'!sv$!v/&niS1o!vy%10KS1p!s=$11hS1qf6O1O2O3Q!v?'g013MS1rf9!{W:Q1?Q1@!tf&8!tf-!}I/Q!}41Q!}/1Q!|\<Q1Vf!s,$!|R$Q!|@6Q!|;5!|3F^Q13f8f7f6O3O5O3f0Q1bf9!x^+9f8!vR&aQ1lf:!wE2:!wE/Q!w@%!sc$nO2S1s!w;4Q1o!v9%p!s3$qf9!w+'!y>':!y+&S1t!yA,9O!yA5!to&:f9!to/;!to2;!to6:!to&!tl89!tl/:!tl3;!tl+u!tl,!u%,v!to,Q1rf=!y@G<O!y@u?O!y@z<f;f:!y@,cf<f;!wE/>!wE2>!wE6=!wE?<!wE/=!wE3>O!#3K2=O!y03!t[,?!t[2?!t[6>!t[?=!t[/>!t[3?!t[4>!t[2Q1rfA!xrG@O!xruCO!xrz@f?f>!xr,!w1$A!w12A!w16@!w1?@!w1/A!w13B!w14A!w14!ss-A!ss/B!ss3C!ss4B!ss0Q1rfE!w|GD!w|vG!w|{DfCfB!w|,!vI'C!vI/D!vI3F!vI4E!vI0f9Q1cfFfE!wG&8Q1Mg0150S1wfFO1!s=16SS1x!s=-4!#<]$86S1yQ!sW%Q!sG,!#<{%8SS1zfGO1O2S1{O3!sw+Q1j!t15:7S1|!t12Q1y!sR&Q!sB,!ui'!t#&}!t#$g01;ZS1~Q1f!sU%g!sq-5!t6/=;S20!s:$zfHO1f0O3S2!sP$mQ2!#?_$KO1S2!#B7%31ipB112!u4%mQ1{g01>XS23!sQ$DQ!#Id%24!s6$IO1S25O2S26!sy%1}Q26!#AX&!s$,Q1rfJ!zhGI!zhvL!zh{IfHfG!zh,!xZ%wfH!xZ0Q1xfI!xU5w!ua%!sB+!xU%zfJ!xU$27!yV2I!sz2|!sz7!sM$!sB-!yQ'!sz&8!sz&!yL$!sP$g!sl-!yL,Q!yG+K!yG'9!yG&9Q!y?%!y:027Q!xm'28!xm:!v'-J!v'7J!v'%J!v'1K!u/%:!v'2J!v'4!sz6!sM$!sB-!v''!sz&;!v'/!sP$g!sl-!v'7L!v''<!ub&<!v'8:!v',;!v'6Q1rfN!{pGM!{pvP!{p{MfLfK!{p3xfL!xY7!uO$xfM!xY1N!w]%=!xY2M!xY4M!xY7!sz$|!sz1q!sz'>!xY/!sP$g!sl-!xY7O!xY'?!x8&?!xY8=!xY,>!xY8!uo1N!uo%N!uo1O!ts%@!uo2N!uo4N!uo7!sz$|!sz1q!sz'A!uo/!sP$g!sl-!uo7P!uo'B!uN&B!uo8@!uo,A!uo4Q1rfR!{HGQ!{HvT!{H{QfPfO!#?|2!xE$!|c$xfP!xE1QO!#@0%!xB-Q!xB4Q!xB7!v6$!sB+!xB'R!xB%C!xB/!sP$g!sl-!xB7S!xB'D!wy&D!xB7!u/+!t6$!xN,C!xN6!uI-R!uI4R!uI7R!uI%R!uI1S!uI%E!uI/!sP$g!sl-!uI7T!uI'F!tt&F!uI@S!uI1E!uI2Q1rfV!zoGU!zovX!zo{UfTfS!#792jfT!ww4U!ww7!ua$!sB+!ww'V!ww%G!ww/!sP$g!sl-!ww7W!ww'H!wJ&H!ww@V!ww1G!ww4!u5-V!u57V!u5%V!u51W!u5%I!u5/!sP$g!sl-!u57X!u5'J!t`&J!u5@W!u51I!u50Q1rfZ!z+GY!z+v\!z+{YfXfW!z+3|fX!wc7!uO$|fY!wc1Z!wc%K!wc/!sP$g!sP'!wc:[!wc'L!w6&L!wc@Z!wc1K!wc2!ty1Z!ty%Z!ty1[!ty%M!ty/!sP$g!sP'!ty:\!ty'N!tL&N!ty@[!ty1M!ty-Q1rf^!y\G]!y\v`!y\{]f\f[!#<S5j!zw%|f\!wO1]O!#<S+!wL$!ud$g!s>%!wL<_!wL'O!vw&O!wL@^!wL0!tJ+!s=,!yQ-!tS$^!tS%^!tS@`!tS'P!tS&P!tS@_!tS9_!tS0Q1rfb!y'Ga!y'vd!y'{af`f_!y',!w%$!z@$gf`!w%+!#8_'gfa!s;%8!s2&Q1Cg01?5S2QQ!s%/!#Wo$!#z7%2RO1S2SO!#9S0f!sr'm!s2&Q23Q24!t3+!sU+!xO7d!xO'T!xO&T!xO@c!xO9c!xO4f!xOGe!xOvh!xO{efdfc!xO%!#`;%0!x?0c!x?-cO1Q!wn6d!wn-d!wn/d!wnDg!wn'U!wn&U!wn@f!wn9f!wn2!t;:h!t;'V!t;&V!t;@g!t;9!s=,!y%%j!y%Gi!y%vl!y%{ifhfg!~R,!vi7j!vi'W!vi&W!vi@j!vi9j!vi0!sY1k!sY9!s=/rfn!wBGm!wBvp!wB{mflfk!wB,!v/-m!v/9n!s=-aQ1l!ti%!#=S$!uu$pO!#pr4oO!#pr-Q1rfr!vhGq!vhvt!vh{qfpfo!vh&^Q1lfr!v72s!v76r!v70g01?ZS2XftfjO!#5J+g01AES2Yft!#5O&!s2%!{0+0Q11Q1b!uK%cfwf1O2S2ZQ1lf3!tS,i!$/8$ifzO1O3S2[!tR&4!tR&S2\!sQ'o!$/+$o!sQ']!s?'!$0v%jf{!s?%^!s?'|!$-q$|f|!s?%_!u1$yg01BjS2`Q1CQ1JO1S2aQ1xf8!y[%`Q1nQ1g!s5%O2Q1yQ2`Q!sI%}!sI1}!#8%&S2bQ1:!xI%p+01BQ1[Q!$5R%Q!$5M&Q13f:p+01@f9O3S2cQ1XQ13g01CGS2df:Q1\O2S2e!sJ-fg01DlQ1\!s`,4g01FVQ1\Q1]!t:%!sX+g01H=g01J6S2gQ1bQ!s|%CQ2Q!$;8%!#?b+!s5%R!#?h+!s$+2S2hO1S2i!xZ$c!tF'2S2j!s8$aQ1lQ!sI%kQ1sO2S2l!s<$!wm'!$+E-!sd$!vE$3S2mQ1tQ!$+#&S2!xM$oO2S2pO2S2qg01JQS2rf:Q2hf8g01L9S2sg01LSS2tg01M5S2uO1g01NMS2v!$,J$Q14Q2tQ2uO1Q2v!th$Q!sB&3eQ2s!#ur$P6S2w!sW,15Q2w!sR&w!sR0!u1%g01QZS2x!sX%S2y!s]+!uP%2x!sc$O2Q2y!sa-i!t001i!t0%!s=&3eS2z!t_+S?S2{!t_1{!t_&{!u33TcS2|!sR1|!sR&|!sR3VGS2}!sR1}!sR&}!u_9WjS2~!u_&30!u_3~!u_'30!sa5YMS31!sa'2!sa231!sa+2!sa5[0S33!sa'4!sa33!sa+4!uS/\TS35!uS035!uS%!s=&3eQ2Xf:!$6H'!#=H$Y!zn%3!#9-%36!#4T%eO?Q2gQ2jQ2pf7!s1$lQ2o!s/$kQ1sg01^7S37!zP%6Q!x,'Q!$75$!u',B!xW&B!wT3_aS38!u#18!u#&!s=%3eO6f4O4!tB$mQ2ng01aES39!s~$of~O1!s0$4Q15f0!|f0!$+%%!$?,%j!}1&f3O6Q!se&j!se+!$6A%f!$#x-!s_%!sR'i!sy&!t<0!$$^-!sF+!sg2fi!{G&f5O6Q!$98$f2O6O4!s$%Q1aQ2iQ2qO2e!wZ$bQ2eO1S3:!s@$!#3[$eQ1\Q2eQ1f!#3E$gf9!$@q-\!#5j'Q2n!#6r$!st&!sl36!t'&;!st=3;!st,!}_,e!uQ&Q!$9P-!t5+1bg01acS3<Q2fO1S3=O!$=M%g01cB!s;&>g01daS3?!s6&@!zD&!tf$3=O1S3AQ3=Q1fQ3@!tg$!s-$!th,AQ3>Q3@!tg/3!$6u&!wO+Q3?Q13Q2df;!#9%$3B!wb$f:O3S3CO1S3DO!$7Q2!u@&2!th$!}B+\O2Q19p+01B!xh&!$Gq%!s9/8Q1y!s%&!#;P&!z=+!#;S'!zO,!s:+|!s:-g01f@S3Ef0O1O2f!$LD&2f|Q17f}O6!t5<@!t54@!t56!s:'3EQ17!t1$0!tC$gcS3FQ24Q25O2S3GQ1m!~p$4O2S3H!~~'5!~v%1!#]v$!{C'1000S3I!sK'!sY$Jg01hKS3Kg01hgS3L!t&%f1!}>$000i242Ha!uS$4S3MQ3JQ3K!si'!t'/!sF$NQ!tl%!uO%C!#5H$!te'!s;%D!#3B$!tl%3!sS,E!uh%!t{/!t;&!tc%!sL%FO1!tj,!td%!ta13!sR0!sx0124p-!#L[$!s%3g01iKS3Og01ikS3Pg01jWS3Qg01kCS3R!sI%klS3S!s1%lUS3TQ!s%'g01m4S3UO1O1S3VO1S3WO1S3XO2S3YQ!sf'mSS3Z!s1%n<S3[!tJ$nO2S3\Q!t#$Q3WO2S3]O3!sZ%!s<'TQ!t&$2!s6'UO2S3^O3O3O3g01neS3_!y5$oQS3`Q3PO1O3g0201S3a!s5$g020QS3b!se$b!tR$20oS3cQ15f4O2f2!s=%Q!s8%6O2S3df7g021MS3eQ15O1O4O4f1Q!sk-!sT&!zI$ff7Q!sO+f3!sG07O2!sD/O4O4g021kS3g!s9$g022IS3hg022mS3i!s;'3XS3!#T9$;g0247S3kg024WS3lQ!sL&Q!sG'Q!sB$5;S3m!uU%5fS3n!s1%6IS3o!s1&lS3!#>G$aO2S3qg027OS3r!wR$EO2S3sO3S3tQ!sW$Q!sR%!wk%uQ!sM&!$6r%2S3vO3O3S3wg0282S3xQ!t@$!sb'q!sW&2QQ1FO1S3yO2O3!sD'!su-!#F?%!$7o$3zO1S3{O2S3|!t,%}O4Q1XO7g028YS3~!#M~$3h!uz7Q!v99Q!v4$!t^-!u7%40g029;S41!sA,3z!sA%2!tD&Q!t?Ag029bS43!t[V!vz%MO2S44Q3xQ3|!u_,:FS45!sc7f9O6!tcD!tGBn!s+-}!wV,42O3O3!tf'C!#cZ+S46O2S47O3!tu$!w}%FO2S48!vC4!tGLw!tG-0O3S49O3Q!t2'!t#+O8!s$%g02:j!t%,kO2S4:g02;Lf0f2Q2sQ1=g02<>S4;!#Bz%!s6$^f0f2O2Q4;O3dg02=J!w;%f1O3O4S4<i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!#;C$9i2:4__x!#CH$:i2;4__x!#U2$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__p!t0%?!#7X:!#<N%2`Q2af0O2S4=!#</$f!#RE0f4O2S4>!sB&5O2S4?O2S4@!#F?&f3f!$=q-f7O2!$Um$!#=V2f7!#=:&f8!#=F+f9!s2$46O2f6!s]/4@!sG&!yQ$A!sJ'7!#;%0!s+2128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!#xe%!#;2&Q2SO2!#>}%!$EX$!s0+x!#<%&6Q1|!$MF$!$Mj%xf@O1f7f8fQf5O<i2@7__arith!x]$@i2A6__sat1!s6$Ai2B!s6%2!s6$Bi2C!s6%3!s6$Ci2D!s6%4!s6$Di2E2HP!s2$E!#AI7!#Jj%!#W&':!#AC1!s7'S4BQ3EQ1\!#AC&e!su&!s>&6Q3B!#UE$!sC/!t:1Q3D!t;0!s6&!t<-!s8,!sz&<Q3C!#VF&!t#,9!s<$!s6$i2F3PW0!uX$FO:Q1rp!#Y#$;Q1]Q2f!#M%$:i2G2Hm!{9$Gi2H2El!s2$Hi2I2Ep!s2$Ii2J2Eo!s2$Ji2K2Hb!s2$Ki2L3Ew!s3%Li2M4HCm'!s4$Mi2N3HR!s3%Ni2O3HC!s3%Oi2P2r!s2%Pi2Q2s!s2%Q!#]_0!#]V+2[Q2\Q2]Q2^Q2_Q2b!u@0!#`u'!#[M52c!#m~+!s+V12P!s+$Q!#bt/vO!#bt1=!#59$f!#T~&=!sU0w!sU1f0O3!sI$!sO4y!sO&S4C!#9p%D!sU'rf{!ub1!#cY'f!#dDh}O!#dDyzfyfxO3S4EO5O3i2R2Cf!vr$Rf1!uz6x!vK1S4FQ4;O3Q39g02=iS4G!u%&!uj5;!us\|!us[S4HQ1^O4i2S1x!s;$SQ13fyfxfwO3S4IO5Q!u$+!x2%f0O3i2T1!#K}$Tg02?KfxQ1OfyfwfkQ3GQ3IQ3MQ!#Kv,fyO!#Ks1fzO!#Kp4f{O!#KmBf|!#KjIf|O!#Kg3Q!#I5%Q!#I-%!#G[&Q!#GP%Q!#BGV!#B<%!#@e$OO2S4J!#@E'!s^@J!s^-C!$ya/!#AQ,!$yA%O1S4LO!#Dc&O7Q4:Q4<!#?<$!#?0$!#?#$!#]]+1O!#;v%OQ!s`$2f!#6E$@!#9a$!#9W$!#9M$!#9C$O6g02A7S4Mg02AQS4NQ11!s%$aQ14!xt,N!sy$EO2S4Og02AkS4!{$%X!|<'0O3S4QO3!#>7%c!s9$2S4RQ1ag02CMS4Sfx!s:%T!u$'OQ1g!#UF$S4UQ4M!#Wg&!s;$Q1gfxO1!#n3'!s9$y!s[$nO2S4VO2S4WO!#W`%!#V,%PO2Q!u;:!u0$E2S4XQ1;Q4Q!$0d&!tq$Q!tc&!t8,O!#@]&Q1x!s8%MO3O2S4Y!t=1O2Q4MQ!vW@13f{fzfyO3S4ZO2S4[Q!v]/{fz!v]%\!v]-z!vI%]!tj$S!vl'^!s5$!vI8y!vI$!v/P[Q!v&&\!v&+!t>%^Q!u\3Q1rf|!#4;0!#4qe~!#4qZQ!$~W'SQ4Z!#xU%!wJC|f{fz!x2%_!wG0|f{!wG%`!wG-{!w8%a!wG&!wV&b!wG=z!wGT!th+}f|f{O3S4cO2S4d!tk0}f|!tk%e!tk-|!t\%f!tk&!tz&g!tk={!tk:Q1rf~!xFs!#`d%!xIfcO5O3S4hf0!v\=p+01@f~f}!xI%i!v\/!sB'!v_$j!v_-~!vP%k!v_&}!s5%l!v_=}!v_4!t]>A!tF&!t`%m!t`3!sE&1O3S4n!tc,!s<'2S4o!tf&~!s5%pQ!#6/-1O1!#3{$!tr+!w+$gf~!#6+,1O1Q4V!t|/rp+01C!xZwE!xZg!v9%B!v>,!$#{$S4q!$A]$!w-7C!sY,!w1%r!w13!sH%f3O3S4s!w11C!#R#$t!w1%!sN%!s8$u!w404!w44!%00$!sW$!w7-4!w74!t7'D!#S'$v!t7,C!s8%w!t705!t745!t7+C!t7-5!t70!xF&G!xFwI!xFmFp+01E!v+$!xF'xf0!v?&Ff7O2S4y!v?,Ff8O2S4z!v?08!v?48O!#TC,!v?+8!v?2!s{'Gf9O2S4{!s{09!s{49!s{+G!s{-9!s{-!w:&K!w:wM!w:mJ!x2$p+01H!w:'|f0!v'&If;O2S4}!v'0<!v'4<!v'+J!v'-<!v'0!sg-=!sg4=!sg+K!sg-=!sg+!vj&O!vjwQ!vjmN!wb$p+01L!vj'~!#[t%!uo$?!uo4@!uo+N!uo-@!uo-!$2,,R!uikT!uifS50!ul&Qp+01P!wf$O3S51!#6V+!s@%fAO3S52f=g02FT!sN$fAf5O3S5!#6g$!v'%!%+2%o!so%1O!sB/!%+k%j!sB7|!sB%|!sB5g02H=S54!sG$54!sG-!sD&I_S55!sD%5!sD+!~q'S56!tl0B!tl+PO1O3S57!to0B!to+P!to4B!to+!sB254!sB$!tj%P!tj,Q55!s?%5!s?+!tc'8!{r&T!xxhU!xx^!xS&Sp+01RfCO3S59!$WW0o!%0>$!vS$R!vS%:!vS0E!vS+S!vS4E!vS+S!vS4E!vS+S!vS1E!vS+S!vS/;!tD0F!tD+T!tc%<!tG0F!tG+T!tG4F!tG+T!tG1F!tG+T!tG'S5=!wr&X!wrhY!wreWp+01VfGO3S5>!wr1jfH!v5+V!v5%?!v50I!v5+W!v54I!v5+W!v51I!v5+W!v5,@!s~0J!s~+X!s~4J!s~+X!s~1J!s~+!s?$!#8p'\!w0h]!w0e[p+01Z!$~I-!uf'L!uf+Z!uf4M!uf+[!uf1M!uf+!s?$O2g02K@!uh$fNfB!sQ+!#lS1!${&$!#lS'NO!#lS1!s7'!$/U4\!s`0!s8+!$/U1!s:&O3Q39Q!#cF-!w<8!wEKa!wESS5A!#:8/B!wK&_p+01^fOO3S5C!#c6/!t5$!#c9%!s\$TS5DQ1:!u0%p+01`Q1QQ5BQ5CQ1ffOO1Q5Cg02Li!t#1!uo3!uH%RQ10Q1Sf0Q1TQ1ffPO1O1S5E!#SW%0S5FO1S5!#H^1!v/<!$h5$!so-H!v7BS5I!v/0JQ!uv$!uY&;!uY+5GQ!sB$!#=I$Q5F!uS$O1!vV-Kg02NO!sA'!s?'4g02P3Q!#8K$_!u\&O!$I-%5L!t|&!s7$S5M!s\&Q37!sU%5Lf[!$F%'!tA&!#_/+iQ5!|2$!s@+!$C:+B!sS4B!sS&B!sS438!sS338!sS%!s@,3eO6g02Qg!sr$5Q!#PP-!w6'Q1!u^'`Q5EO2S5N!se$fPO3S5OO2!#P\-g02RAS5PQ5Nf0O2S5Q!sR+O3S5RO3i2U2ck!w_$Ug02SgQ38Q3<!wE$L!w>+O1O1Q3O!#@5$UMS5S!vn+!s=%Q5Sg02Vh!z['1nO2O1Q3`Q15O1O3O3O2S5TQ2s!#`X+!tu,Q5PQ5LQ5TO2!tA,3O2O4O6Q4N!v+'a!v/0!zT/Q5NO1Q!zF75!|9$RO3Q1lQ5QO!$<Q&U!#]x%!t$D!w2%a!yj&Q!yj'U!wZ+!s9$S5V!{j63Q5U!wp$fQO3S5W!ul6U!w^%X!sM+!#UF$lQ5X!tz,!#3$%b!}VJaO1Q!t^8!}J/Q1^Q5W!$`W0!uzAc!uz&S!uz'Y!uz+!s9$!uw9Y!u0$fSO3!ut6Y!ut%Z!sJ,!ut'!$wV+!tcAd!tc&T!tc'[!tc+T!tc=[!uF$fT!tc8[f!so$\!sJ,!tc'\O!#7S&f!wQJe!t\+UO!#97D!#=F$!uP&e!uP&!s_$!|#%dfU!#=W-!v6?f!sd&V!v6']!tX+V!v6=]!tG$fV!v68]f3!tU%!sG%!v3'P!t@&g!t@&W!t@%f4!~`%!#:-6!vD3h!tj+X!tj8S5!$|A1Z!#9E/_!vS,h!tS&X!um'`!ti$fXO3S5a!#<b3j!#<b/!#:+/iQ5^Q5_Q5a!uy-`f5O2S5b!s{-cf1!s^2!tl$Q5!$]_%Q!sT&g02WHg02XnfXQ1MO!#|f$S5dO3S5eg02ZTQ!t#-faQ5bQ5dQ2!tw$h!sB&^Q2s!$Zu,!v[&!#9I$!$[4,5b!sE0!#9{'2w!sX0!$[5$!sS%w!sS4!$Zq&!sY+S5fO!$XU1x!sd$O2Q5f!$[6-!t431i!t4%!s@,3eS5g!td'{!td4{!td&{!u95|!sS4|!sS&|!sS5}!sS4}!sS&}!uf;~!uf-h!uf3~!uf+h!s_331!s_-i!s_231!s_+i!s_43!s_-j!s_33!s_+j!#?3,5!uN335!uN%!s@,3eg02\>!|d-!$[?,5bO1S5kO2Q1mQ5k!$[?+g02]!|B'fPO3f0Q!wn$g02_Hg02_n!sZ%1gQ5dO1S5lQ1nO2e!$&+7!uN-m!$O#2i!u3%!$O#3jO!$&83S5n!$O&5k!$&>4S5o!$O,;kO!$&D3S5p!$>V/3OQ3PQ3Q!$N$&2`TS5q!s1%a=S5r!s1&^S5s!$Fy%!$Ma&V!#K<$^O3Q3_O2!$'F&O3!$'H+!$L7,2O2!$Lp2!$'f$f3!sH&3O2!$Lm$!$L[+!$+&'!$F&WsQ41Q3v!$&v%S5t!$FyB!$,8]!$Iy&4!%TA$5u!$,=&!$HY95!$HY/5tO8O8!$+f:!xW$8!s+$9!s+$:!s+$?S5v!$Cj04Q15f0f!#R1&8Q1Mf3!#:5$!sC&2f3!$9g3!$Ap6?S5w!$A[-k!$A[%S5x!s8-!#\E$!s0%f]O1fHfvO6!$-H,!$-B/i2V!$@o$!uS%V!~R'o!|d$!ss&!$>4$!|h05mQ5nQ5oQ5pQ5vQ!tg$!tU1j!s0,!tU$D!tU?!tK1j!tK&j!tK\|!s0,!tK$@!tKM|!tK&|!tKE!$IC8!}t$g02b<Q3^!}|+Q3Z!s+$[!zR$aO2S5y!}^&!sE/\!$Xr,XO1!~+%!sG$!~_$Q!~Z$Q5sQ1!%\:$3YO3!sb&5yQ3]!#AF$!~\&!~^?!~L02!s<1ff6!$XJ,!s2-!$Y#4!sg&6!s6'df4!sU0!#3@m!$P{-t!$Vt53y!~D%z!uv%!sF12QQ3{!sF%{!sF$41!sx1!$X1'vO3Q49O3S5|!sk,5u!vu$!$V@G!u=A5{Q41Q!#49+!sr_!$:o$5z!srJ!#6H\40!#68A8!$Wk0!x6F!x0-44!wx%xQ5!$Y$&!$U}&!#6|Q;!s+$<!s+$=!#76$!$Sw9!~J%!$R8$!$Sp&4!|@$4?O!#a//f1!$Rz'2!#`w+f!#jb$!#b>%f6!&1X$8Q1Of!%-e&8Q1Mf5!$T,/!$Tg&!$F%$!$U+,5O2Q4A!#?V2!#8bE!$ST4?!#5c%|!%F&,!#5g-!#5{+x!s0,f]O1f>f@fMfvO;!#6#B8!$Q</5!%;b$!uO%5l!uO0!t3&f!sH-!tO%!s8$!#Cq$;!#Lr%i!y@$!#Mq'!$NY55eO5O3e!$QM'!sX2!#L]%!sJ+!#Rt3!#N|%!#Vy0aO5g02bhS5}!sV'!sP3!sN&7O6i2W3HC!#]=$Wi2X4STEP!s4$Xf1f0O2n20!#P@&12!s/&i2Y1H!sK$Y!s+$U!sQ+1!sQ,12S!sQ$Z1e!w,$Z!uZ&`!uZ1!#Qq;_O1Q5M!#YbFK!v?>G!s+$I!sV%S5~!sY&CO5S60Q!v@0GQ5~!sC&7O6!t|/60!t-6!#ip,5A!u}$1S61!t-,!t'$5!sW'QQ61!t',i2[3PH!$ZQ$[i2\2_!vm%\i2]3El!$_A$]!wG21!wG,!wB%i2^3E!$_n%^!sSE_3Eo!sS%_!sS?212Y!us&!%hb1!#psYSO!#ps]52!xK&i2`3Hb!u6%`i2a3Hn!s3%a!upEb3HP!sS%b!sSEc3HR!sS%c!sSEd2EQ!s2$d!{i2!sR6e2r!s~%e!sR7!|=%!sR%f0O1!$H5;_!$H5&`!$H5'!$E+$b!$H54!sj;d!sj'e!sj+!$D'$g!sj2Q!$Ac84i!sg'j!sg+!$A3$l!sg+!sY3m!sY'n!sY+!$?~$!$?u$!$?M'!$MA0!s8$M!#}w&Q!$=U24r!s|'s!s|+!$<q$u!s|,4!s|44!s|11aQ!$<>%w!s\,5!s\45!s\-Q4xf0Q!$9[%z!s\,8!s\48!s\/1aQ!$9$%!$8U'!sT1!&@\&O2Q!$6]$}!sT,<!sT4<!sT,!sL+=!sL4!%'W'!$3k$m!$3h%!sL2@!sL&g02d!~W%!$3R+50Q51Q52f=Q53Q!$/V$57Q58Q12Q59O1f0Q5:Q!$&]$5<Q5=!s?$>!s?%?Q5@g02f@p+01Zp+01Yp+01XfJp+01TfBf5f1!%25&7!s+$ef0p+01[Q1fp!$%H&g!s0&O4Q1ef1p!#~D$f!#|V$gfLO1O4!#?A&012!%H%%!tB$O!%Ds/!s9+!%Dv0!t7+!&9~-2g!sj&[!sj5[!sj/S6!#Z\%!t^%!sj+fWQ62!%-e&!s`'\!s`+!#C@$!$a6%!%4p$2O1Q4;!%5~'RQ1Mf0O6!sO/Q1M!$aS&63!$aS$1`Q1=Q6!$e,$=p-0f0g02giS64Q3Ki2f1bn0112f!#6z&!t,$Zg02hFS65Q4;!t3$64g02hbS66!uD&N!uD&f0O!$mi$Y!s+$Ri2g2F!sk%g!#7Y%\!&O_$!v}$!x#&X!x#+X!x#&!sG&[Q1ffK!x$%K!x$,e!%2%%Z!#z9$VO6O!#G5$\!s+$^!#?z<!#68$!s+$_!sL?212YO9i2h3Hh!#75$h!s+$`!#8;B!s+$b!sLHc!sLHd!sLH!#8{Gn21!sD'2!s/$!s'$i2i1o!uh$i!#BO6PQ1;Q4H!#AQ%67!#<_$4I!#@I%;!sN,67!s@&7O!$x`$R!zK&4Fg02iAS68O3!#kr'fzQ1Y!sW%Q1XQ4Ig02ia!sB$XQ4IO3g02kGQ!$lO%g02kiS69!|k&!s<%3S6:Q4DO2!$j3+z!|{-2!{Q$9!}F/f{!~/1!|:&f1O1Q!tl%!sR-~!sR/!$kO/!sH'|!~91;!}3,4;!sx&f!yT%R!s+$Z!&`V$2lLQ6;O!$lC,68!tO+`!s9/!}\,Q3KQ64!}R7Q65Q68!}M&Q66!#4-2!&J8-3!}V/0!}V$j1n!s1$jf0O1i2k1rn10212f12k00021012Z1112jf2O!#Eb$fi2l2r!|4%lQ6:f4fzfxfpflf7!#nA'!$k>$f6f0O1!s;'ofx!#M$$!s5%j!s51|!s5%g02le!s7$8g02mS!s1+nHO3!$4=/x!#Mu/!s5%O2O4!#O0%gQ1rfz!{41!#Mt54I!#Dj%!v0%!w%&1020101f0!uj&R!up'm4TAIL!s4$mi2n3HL!v#%ni2o3Hb!#TK$oi2p3HC!$xx$p!}x=i2q3RNO!sM$qi2r3RNI!s3$r!#E'Ds3RIN!s3$s!sSEt3RH!t5%ti2u2RB!s2$u!s_C!#F,Dv3RPL!s3$v!sSEw2R!sR%w!sREx2R!#Pp$x!sREy3RN!#M1$y!sSEz2R!sR%z!sRE{2R!w%%{!sR=i2|7HR_copy!xw$|i2}3HW!w$%}i2~3HWF!s3$~!wnD303HM!sS$30!sSE12HR!sR$1!u@D322HC!sR$2!u@>332HWpB2133i343H!%%G$34Q1rf6!|W1!#N},!$z2,5O!%a|t8O1!$|^v_!#YJ+!uR$g02nmS6<Q!$7p%!sl$Ei351E!vV$5!s+$!#BM$ki361c!s7$!#;0$0i372w!w3$37g030QQ17Q6<O2eo").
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
