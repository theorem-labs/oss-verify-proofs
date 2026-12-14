(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inftrees InflateFast InflateArms Inflate.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage AdlerModel RefInflateSafeD RefInflateSafeT RefInflateSafeH RefInflateSafeK RefInflateSafeA1 RefInflateSafeA4.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import InflatePsi InflatePsi1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InflatePsiA4 () := KReplay.lz_vm "#%-EI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<InflateState2iw00!t2~tate=i!s3%_state!t=~!t=%5icall!t5~!t5'regs00C!t5t?Ref!t8'afeD4WINVK!xv~!xv&1I47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!uyw!tj07is_mode!t5~tate4HEADC:!t2q4UnpW1Z:!t7&Psi3PPw!t4z;!t4,1;PP_bind_run!xF29Datatypes4unit!x-~!x-%2gs!tP=bool!tP~!tP&AMC56Stdlib6ZArith6BinInt1Z3eqb!{#~!{#'wrapK!|T?1!tSu!x~'Arms8set!|T~!|T+6TYPEDO!t4~tate5abind!vP~rms8NEEDBITS!w}@2!sD=8positive!sKI3!uE~rms4HOLDC!}><andb!sD=negb!|P<4land!uXG1!y+~tate8is_wbits!#3U~ate2u!t0~!t0$:iset!uB~!uB,4aretK!#8o@1!ud~!ud,check!t8~tate;icrc32_init!|}~rms4CRC2!#4O~ms8INITBITS!#6k~ate5FLAGS!vM~rms4!u>$!zE;3or!#4,<6modulo!tnu6ZIface6wrap64!#?#<add!tK|5shl32!ur=shiftr!wb~rms6go_ba!uZ}JMSG_incorrect_header!~m{!tB&:Z_DEFLATED!t2|NMSG_unknown_compression_metho!#@L~rms8DROP!|c$!zv<ltb!ur|G!xB%valid_window_size!uk~rms3aux!#5c~ate8ivar_ref!t6~tate9iset_dma!uG~!uG$!#<k$flags!wc~rms?set_adl!~:}!uN0=i!t:$!#>'{!#Ld0DICTID!t4~tate4TYPE!t2u!#\^1H5gs_eqC!#[S66eq_ind!#[o73and!#^M~!#^M'COR!u|~!u|&D4RE!#A'v!t532MF!yL~!#V|$r_hold!t5~!t5'!#Kvx!vQ4W!vQ~!vQ$6ir_put!#<%;2l!#3W~!#R%&!#7:y:AdlerModel;!#75%anon!uG~!uG'!#8E~!#8E&6ir_ou!wev!#@g%7arr_le!vM~!vM$9ic_outbuf!#h`~!#h`$2PP!{P>e!#3>~!#3>%next!#5\~!#5\&av!uD~!uD$8ic_inpu!uE~!uE+left!#6l~!#6l%HB!|[~rr_ge!#6g<3pow!tLu@!uY1A1;CORE_length!~7~!~7%s!t7&!#oz;6option!#B&v5ZProg3bl!#HL~!#HL$s!#O]&blkK!uaC2!#9t~!#9t%wsize!#FT73not!xe~!xe'!v-%!u`~!u`+!#5?~!#5?'s_w!#7^~!#7^'!|>$s!t5~!t5'work!vT~!vT'code!uE~!uE+san!{U98!#O'$_r!tS~tate6LENEXT!#8'<sub!w6~!w6'extra!t6~tate4DIST!xB~!xB$DISTEX!t5~!t5$5MATCH!t3~tate3LITK!zZ72eq01!#Fq~!#Fq$4pe!#zQ-!$,k71!$8O~!#vx%s00K!t4~!t4+1!#:}~!#:}$!$,5&!$4I~!$4I$7PP_ARun!y=~!y=&9PPw_trans!#4s<mul!sC<>pow_pos_nonneg!#^u74True00!sj<:pow!sf&!zo=list01I4!sj&9micromega:ZM!s1';!t#%!vG$!$=$-!sr80K!sr56VarMap1t03!sD@2I!sD?!t$75Tauto8GFormula05!sh6=Ring!uC+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr02!stD3Op2!w%8!sp2!sIF5!sIE!u%F4!w&<8B!up&!sH6!z9-CZ!sT$Checker_sound!sXA=!sX0C!yg<4find!#8~~!#8~%PSIW!#;Z~ate3w!#Bp~!t1'!#ev~!#ev$H;!#8Z&_eq!#<RA2!t\~!t\&=!$<u&_spec!#4g?!$L/9or!#6,3!#@;&x!#oW~!#oW%H6pulled!#>g~!#>g'!wW~!wW&K:!uE%!#e|x!#KG0ir_re!t4~!t4$5ir_in!#A-~!#A-%!vW'psi!z3~!z3&7HOLD!#xU4!}w,9andb_prop!$3d<eqb_eq!t{u!#`O24:wbits_step!#=gE7!#<qH!~m95False!~V~!~V+5us!v\x!z|0:!$@`%upd!#E5A!~yv!$:C&wrap8!u_~!u_%rset_!$G9~!$G9%!t8&!#|bx!#<[3!$CK&_eqK!#B1?!#Iv/3!{iD5Psatz06!sOK5!sOK7!sOK2!zO<3nat!sEC1!v+N2!sRN1!u5K4!#H#=3Pol01!$Uo?3!#4wE8!sJF!snG:!sJ<!#M<$2!sjF!#LFI5!{yu!$8s-5BITSv!#;e~!#;e%!}%&!uD~rms7set_msg!#4_~ate3BA!$9q~!#[g$c!uB|!wb3:!t8&_eq!#PG59SatDivModCZ_mod!#YR%!s,&!#;&{6wrap3!#L^~!#L^%;!$I/&!z\x!#IC2>mod_pow2_range!uU~!uU&9!~?$_mod!#EM;=!$R3$!x@|!#ET38aux_ref'!|S~t!$\l$!$G&'!w0~!w0&B!$H>1!#?G8!#8U26!|P|9!|P%_id!#<G=!#]H%7!#<I=N02!#Nk~!#Nk%=!$v>&leav!#j4~!#j4&:PPw_!#P0$!#:3~ms8arm_!${2}!#lY/arm_psi".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section HeaderArms.
  Variable iv : ivariant.
  Variable flush : Z.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma arm_HCRC_psi : arm_psi HCRC arm_HCRC.
  Proof.
    intros w0 s c r HW E HQ. unfold arm_HCRC. arun2 gs_eq.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    pose proof (CORE_length s HC) as HL0.
    acase2 Cf.
    - aflat.
      destruct (NEEDBITS_spec c 16 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
      + eapply PP_bind_run; [exact EQ|]. cbv beta iota.
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_psi r r1 HP1) as PS1.
        aflat. arun2 HOLD_eq. aflat. arun2 gs_eq. acase2 Cbad.
        * aflat. arun2 go_bad_eq. arun2 aret_eq. rewrite aret_eq. apply PP_ARun. ppw E HQ.
        * aflat. arun2 INITBITS_eq. arun2 aret_eq. aflat. arun2 set_adler_check_eq. rewrite set_mode_eq. apply PP_ARun. ppw E HQ.
      + eapply PP_bind_leave; [exact EQ|]. exact (PPw_pulled w0 s c r r1 HQ HP1).
    - arun2 aret_eq. aflat. arun2 set_adler_check_eq. rewrite set_mode_eq. apply PP_ARun. ppw E HQ.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma PP_name_like : forall w0 flag s c r M (K : bool -> AM unit),
    WINV (mkW s c r) -> is_mode s = M -> (M = NAME \/ M = COMMENT) -> PPw w0 (mkW s c r) ->
    (forall w', WINV w' -> PPw w0 w' -> PP w0 (K false w')) ->
    (forall s' r', CORE s' -> REGS c r' -> common s' -> is_mode s' = M -> is_wbits s' = is_wbits s ->
                   is_length s' = is_length s ->
                   ir_bits r' = ir_bits r -> ir_hold r' = ir_hold r -> ir_out r' = ir_out r -> ir_put r' = ir_put r ->
                   ir_left r' = ir_left r -> 0 <= ir_have r' <= ir_have r ->
                   PPw w0 (mkW s' c r') ->
                   PP w0 (K true (mkW s' c r'))) ->
    PP w0 (abind (name_like flag) K (mkW s c r)).
  Proof.
    intros w0 flag s c r M K HW E HM HQ KF KT.
    assert (HW' : CORE s /\ REGS c r /\ (common s /\ ir_bits r < 8) /\ ir_out r = arr_len (ic_outbuf c) /\ (is_wbits s = 0 -> ir_put r = 0)).
    { pose proof HW as HW1. destruct HM as [-> | ->]; [winv_open2 HW1 E HC HR | winv_open2 HW1 E HC HR]; repeat (split; [assumption|]); assumption. }
    destruct HW' as (HC & HR & [HCm Hb8] & HWF & HWB). regs_open HR.
    assert (Hpd : pend s = 0) by (unfold pend; rewrite E; destruct HM as [-> | ->]; reflexivity).
    assert (HQ' : forall s' c' r', is_mode s' = M -> ir_put r' = ir_put r -> ir_bits r' = ir_bits r -> 0 <= ir_have r' <= ir_have r -> PPw w0 (mkW s' c' r')).
    { intros s' c' r' A1 A2 A3 A4. eapply (PPw_trans _ _ _ HQ). unfold PPw, PSI, PSIr. cbn [w_r w_s]. rewrite Hpd.
      assert (Hpd' : pend s' = 0) by (unfold pend; rewrite A1; destruct HM as [-> | ->]; reflexivity). rewrite Hpd'. unfold PSIW. lia. }
    unfold name_like. aflat. arun2 gs_eq. acase2 Cf.
    - aflat. arun2 gr_eq. acase2 Ch0.
      + arun2 aret_eq. apply KF; [exact HW|exact HQ].
      + apply Z.eqb_neq in Ch0. aflat. arun2 aget_eq. cbn [w_s w_c w_r].
        pose proof (scan_zero_spec (ic_input c) (ir_next r) (ir_have r) ltac:(lia)) as SZ.
        destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len]. ired.
        assert (STEP : exists ck, (if hcrc_on s then crc_input copy else aret tt) (mkW s c r) = ARun tt (mkW (iset_check s ck) c r)
                       /\ (hcrc_on s = false -> ck = is_check s)).
        { destruct (hcrc_on s).
          - eexists. split; [reflexivity|]. intros X; discriminate X.
          - exists (is_check s). split; [|reflexivity]. unfold aret. f_equal. destruct s; reflexivity. }
        destruct STEP as (ck & STEP & Hck).
        aflat. eapply PP_bind_run; [exact STEP|]. cbv beta iota. aflat. arun2 ur_eq.
        assert (HCm' : common (iset_check s ck)).
        { destruct (hcrc_on s) eqn:Hh.
          - eapply (common_hcrc s s); [exact HCm | exact Hh | reflexivity | reflexivity | reflexivity].
          - rewrite (Hck eq_refl). common_keep HCm. }
        rewrite (wrap32_id (ir_have r - copy)) by lia.
        acase2 Clen.
        * arun2 aret_eq. apply KF.
          -- unfold WINV. cbn [w_s w_c w_r]. sacc. rewrite E. split; [core_keep HC; apply CORE_length; exact HC|].
             split; [regs_solve RIN|].
             split; [destruct HM as [-> | ->]; mred; (split; [exact HCm'|exact Hb8])|].
             split; [destruct HM as [-> | ->]; mred; exact HWF|]. exact HWB.
          -- apply HQ'; sacc; [exact E|reflexivity|reflexivity|lia].
        * arun2 aret_eq. apply KT; try reflexivity.
          -- core_keep HC. apply CORE_length; exact HC.
          -- regs_solve RIN.
          -- exact HCm'.
          -- sacc. exact E.
          -- sacc. lia.
          -- apply HQ'; sacc; [exact E|reflexivity|reflexivity|lia].
    - arun2 aret_eq. apply KT; try reflexivity; try assumption. lia.
  Qed.

  Lemma arm_COMMENT_psi : arm_psi COMMENT arm_COMMENT.
  Proof.
    intros w0 s c r HW E HQ. unfold arm_COMMENT.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    apply (PP_name_like w0 4096 s c r COMMENT _ HW0 E (or_intror eq_refl) HQ).
    - intros w' HW' HQ'. cbv beta. aleave2. exact HQ'.
    - intros s' r' HC' HR' HCm' E' Ewb EL Eb Eh Eo Ep El Hh HQ'. cbv beta iota. arun2 set_mode_eq.
      apply (PP_arm HCRC arm_HCRC _ _ _ _ arm_HCRC_psi).
      + winv_split.
        * core_keep HC'. apply CORE_length; exact HC'.
        * exact HR'.
        * split; [common_keep HCm'|]. intros _. rewrite Eb. exact Hb8.
        * rewrite Eo. exact HWF.
        * rewrite Ep, Ewb. exact HWB.
      + reflexivity.
      + ppw E' HQ'.
  Qed.

  Lemma arm_NAME_psi : arm_psi NAME arm_NAME.
  Proof.
    intros w0 s c r HW E HQ. unfold arm_NAME.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    apply (PP_name_like w0 2048 s c r NAME _ HW0 E (or_introl eq_refl) HQ).
    - intros w' HW' HQ'. cbv beta. aleave2. exact HQ'.
    - intros s' r' HC' HR' HCm' E' Ewb EL Eb Eh Eo Ep El Hh HQ'. cbv beta iota. aflat. arun2 us_eq. arun2 set_mode_eq.
      apply (PP_arm COMMENT arm_COMMENT _ _ _ _ arm_COMMENT_psi).
      + winv_split.
        * core_keep HC'. lia.
        * exact HR'.
        * split; [common_keep HCm'|]. rewrite Eb. exact Hb8.
        * rewrite Eo. exact HWF.
        * rewrite Ep, Ewb. exact HWB.
      + reflexivity.
      + ppw E' HQ'.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma arm_EXTRA_psi : arm_psi EXTRA arm_EXTRA.
  Proof.
    intros w0 s c r HW E HQ. unfold arm_EXTRA. arun2 gs_eq.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    pose proof (CORE_length s HC) as HL0.
    assert (Hpd : pend s = 0) by (unfold pend; rewrite E; reflexivity).
    assert (HQ' : forall s' c' r', pend s' = 0 -> ir_put r' = ir_put r -> ir_bits r' = ir_bits r -> 0 <= ir_have r' <= ir_have r -> PPw w0 (mkW s' c' r')).
    { intros s' c' r' A1 A2 A3 A4. eapply (PPw_trans _ _ _ HQ). unfold PPw, PSI, PSIr. cbn [w_r w_s]. rewrite Hpd, A1. unfold PSIW. lia. }
    (* [comment removed for export] *)
    assert (TAIL : forall s' r', CORE s' -> REGS c r' -> common s' -> is_wbits s' = is_wbits s ->
              ir_bits r' = ir_bits r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> ir_left r' = ir_left r -> 0 <= ir_have r' <= ir_have r ->
              PP w0 ((us (fun s0 => iset_length s0 0) ;; set_mode NAME ;; arm_NAME)%am (mkW s' c r'))).
    { intros s' r' HC' HR' HCm' Ewb Eb Eo Ep El Hh. aflat. arun2 us_eq. arun2 set_mode_eq.
      apply (PP_arm NAME arm_NAME _ _ _ _ arm_NAME_psi).
      - winv_split.
        + core_keep HC'. lia.
        + exact HR'.
        + split; [common_keep HCm'|]. rewrite Eb. exact Hb8.
        + rewrite Eo. exact HWF.
        + rewrite Ep, Ewb. exact HWB.
      - reflexivity.
      - apply HQ'; sacc; [pend_lit; reflexivity|exact Ep|exact Eb|exact Hh]. }
    acase2 Cf.
    - aflat. arun2 gr_eq. cbv zeta.
      set (cp := if ir_have r <? is_length s then ir_have r else is_length s).
      assert (Hcp : 0 <= cp <= ir_have r /\ cp <= is_length s) by (subst cp; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
      match goal with |- PP _ (abind (abind ?m _) _ ?w) =>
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
      aflat. eapply PP_bind_run; [exact STEP|]. cbv beta iota. aflat. arun2 gs_eq. acase2 Clen.
      + arun2 aret_eq. aleave2. apply HQ'; sacc; [pend_lit; rewrite E; pend_red; reflexivity|reflexivity|reflexivity|lia].
      + arun2 aret_eq. apply TAIL; first [ core_keep HC; lia | regs_solve RIN | common_keep HCk | sacc; first [reflexivity | lia] ].
    - arun2 aret_eq. apply TAIL; first [assumption | reflexivity | lia].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma arm_EXLEN_psi : arm_psi EXLEN arm_EXLEN.
  Proof.
    intros w0 s c r HW E HQ. unfold arm_EXLEN. arun2 gs_eq.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HCm Hb8].
    pose proof (CORE_length s HC) as HL0.
    assert (Hpd : pend s = 0) by (unfold pend; rewrite E; reflexivity).
    assert (TAIL : forall s' r', CORE s' -> REGS c r' -> common s' -> is_wbits s' = is_wbits s ->
              ir_bits r' < 8 -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> ir_left r' = ir_left r ->
              8 * ir_have r' + ir_bits r' <= 8 * ir_have r + ir_bits r ->
              PP w0 ((set_mode EXTRA ;; arm_EXTRA)%am (mkW s' c r'))).
    { intros s' r' HC' HR' HCm' Ewb Hb Eo Ep El Hm. arun2 set_mode_eq.
      apply (PP_arm EXTRA arm_EXTRA _ _ _ _ arm_EXTRA_psi).
      - winv_split.
        + core_keep HC'. apply CORE_length; exact HC'.
        + exact HR'.
        + split; [common_keep HCm'|exact Hb].
        + rewrite Eo. exact HWF.
        + rewrite Ep, Ewb. exact HWB.
      - reflexivity.
      - eapply (PPw_trans _ _ _ HQ). unfold PPw, PSI, PSIr. cbn [w_r w_s]. rewrite Hpd. pend_lit. unfold PSIW. lia. }
    acase2 Cf.
    - aflat.
      destruct (NEEDBITS_spec c 16 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
      + eapply PP_bind_run; [exact EQ|]. cbv beta iota.
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_psi r r1 HP1) as PS1.
        aflat. arun2 HOLD_eq. aflat. arun2 us_eq.
        destruct (hcrc_step (iset_length s (wrap32 (ir_hold r1))) (CRC2 (ir_hold r1)) c r1 ltac:(common_keep HCm) ltac:(eexists; reflexivity))
          as (ck & STEP & HCk).
        aflat. eapply PP_bind_run; [exact STEP|]. cbv beta iota. aflat. arun2 INITBITS_eq.
        apply TAIL; first [ core_keep HC; apply wrap32_range | apply REGS_init; exact HR1 | exact HCk | sacc; first [reflexivity | lia] ].
      + eapply PP_bind_leave; [exact EQ|]. exact (PPw_pulled w0 s c r r1 HQ HP1).
    - arun2 aret_eq.
      assert (F0 : Z.land (is_flags s) 1024 = 0) by (destruct (Z.eqb_spec (Z.land (is_flags s) 1024) 0); [assumption|discriminate Cf]).
      apply TAIL; first [assumption | reflexivity | exact (Hb8 F0) | lia].
  Qed.

  Lemma arm_OS_psi : arm_psi OS arm_OS.
  Proof.
    intros w0 s c r HW E HQ. unfold arm_OS.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR.
    destruct (NEEDBITS_spec c 16 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    - eapply PP_bind_run; [exact EQ|]. cbv beta iota.
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_psi r r1 HP1) as PS1.
      aflat. arun2 HOLD_eq. aflat. arun2 gs_eq.
      destruct (hcrc_step s (CRC2 (ir_hold r1)) c r1 HMF ltac:(eexists; reflexivity)) as (ck & STEP & HCk).
      aflat. eapply PP_bind_run; [exact STEP|]. cbv beta iota. aflat. arun2 INITBITS_eq. arun2 set_mode_eq.
      apply (PP_arm EXLEN arm_EXLEN _ _ _ _ arm_EXLEN_psi).
      + winv_split.
        * core_keep HC. apply CORE_length; exact HC.
        * apply REGS_init. exact HR1.
        * split; [common_keep HCk|]. intros _. cbn. lia.
        * rewrite Eo1. exact HWF.
        * rewrite Ep1. exact HWB.
      + reflexivity.
      + ppw E HQ.
    - eapply PP_bind_leave; [exact EQ|]. exact (PPw_pulled w0 s c r r1 HQ HP1).
  Qed.

  Lemma arm_TIME_psi : arm_psi TIME arm_TIME.
  Proof.
    intros w0 s c r HW E HQ. unfold arm_TIME.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR.
    destruct (NEEDBITS_spec c 32 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    - eapply PP_bind_run; [exact EQ|]. cbv beta iota.
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_psi r r1 HP1) as PS1.
      aflat. arun2 HOLD_eq. aflat. arun2 gs_eq.
      destruct (hcrc_step s (CRC4 (ir_hold r1)) c r1 HMF ltac:(eexists; reflexivity)) as (ck & STEP & HCk).
      aflat. eapply PP_bind_run; [exact STEP|]. cbv beta iota. aflat. arun2 INITBITS_eq. arun2 set_mode_eq.
      apply (PP_arm OS arm_OS _ _ _ _ arm_OS_psi).
      + winv_split.
        * core_keep HC. apply CORE_length; exact HC.
        * apply REGS_init. exact HR1.
        * common_keep HCk.
        * rewrite Eo1. exact HWF.
        * rewrite Ep1. exact HWB.
      + reflexivity.
      + ppw E HQ.
    - eapply PP_bind_leave; [exact EQ|]. exact (PPw_pulled w0 s c r r1 HQ HP1).
  Qed.

  Lemma arm_FLAGS_psi : arm_psi FLAGS arm_FLAGS.
  Proof.
    intros w0 s c r HW E HQ. unfold arm_FLAGS.
    pose proof HW as HW0. winv_open2 HW E HC HR. regs_open HR. destruct HMF as [HWb HCk0].
    pose proof (CORE_length s HC) as HL0.
    destruct (NEEDBITS_spec c 16 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & Hn1 & Hb1)|(r1 & EQ & HR1 & HP1 & Hb1 & Hh1)].
    - eapply PP_bind_run; [exact EQ|]. cbv beta iota.
      pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _). pose proof (pulled_psi r r1 HP1) as PS1.
      aflat. arun2 HOLD_eq. aflat. arun2 us_eq. aflat. arun2 gs_eq.
      assert (BADc : forall msg, PP w0 (go_bad msg (mkW (iset_flags s (swrap32 (ir_hold r1))) c r1))).
      { intros msg. unfold go_bad. arun2 set_msg_eq. rewrite set_mode_eq. apply PP_ARun. ppw E HQ. }
      acase2 C1; [apply BADc|]. acase2 C2; [apply BADc|].
      assert (HCm1 : common (iset_flags s (swrap32 (ir_hold r1)))).
      { split; [exact HWb|]. intros _. exact HCk0. }
      destruct (hcrc_step (iset_flags s (swrap32 (ir_hold r1))) (CRC2 (ir_hold r1)) c r1 HCm1 ltac:(eexists; reflexivity)) as (ck & STEP & HCk).
      aflat. eapply PP_bind_run; [exact STEP|]. cbv beta iota. aflat. arun2 INITBITS_eq. arun2 set_mode_eq.
      apply (PP_arm TIME arm_TIME _ _ _ _ arm_TIME_psi).
      + winv_split.
        * core_keep HC. exact HL0.
        * apply REGS_init. exact HR1.
        * common_keep HCk.
        * rewrite Eo1. exact (proj1 HWF).
        * rewrite Ep1. exact HWB.
      + reflexivity.
      + ppw E HQ.
    - eapply PP_bind_leave; [exact EQ|]. exact (PPw_pulled w0 s c r r1 HQ HP1).
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma arm_HEAD_psi : arm_psi HEAD (arm_HEAD ivar_ref).
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflatePsiA4 ()) [] "#1AFp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g001TS10g003Cg004jS11g006QS12g0088S13f2f1f0O3O1g009\S14g00:6S15g00:TS16f!sB%<;S17O3g00=_S18f5Q13f4f3f2O3O2g00?ES19Q!t=$A4S1:f6g00ATQ10Q10f0i201spB0120O2S1;!sP%C6S1<g00CVS1=Q1:!t9$E8S1>g00EUS1?f0!s:$G<S1@!t6$GZS1Ag00IAS1B!sB$JgS1CQ1:Q1:g00LLS1Dg00N3S1Eg00NQS1FQ!s%'g00O6S1GO1O1S1HO1S1IO1S1JO1S1KO1S1L!sp$CQ15!sv%O[S1M!s4$<Q!tr,Q>S1Ng00Q\S1OQ!t}$R:S1PQ1?f2O1Q1E!t>$!t6&QO2Q1@O!s?$>f0Q!tg$RXS1RQ!s%0!tv+!s5+RQ1IO1!s$;S1SO2S1TO2Q!ux'!tu-!te%S=S1U!tb%!v_%TeS1V!wE%VGS1W!t^$!tS-!u&&XO1S1YO1S1ZO2S1[!x&&1S1\g00X1!v<%YUS1]O2S1^n010!s#$20000!vc'!ta%!t=&Z5S1_f0g00[_S1`O2!sz%S1aO1S1b!sZ/g00]JS1c!u/%!s>0^mS1d!s4$Ag00`TS1eO1pB0000S1fO4!s1'g!s1'!s9,hO4!xI/b9S1i!us$!xr$jO1S1k!xY4c\S1lQ1>Q!xL%3!xL&GO1!xD&Q!xp'd9S1mg00dYS1ng00f9S1og00fVS1pf0Q1jO2S1qg00h5S1rf1!s8$O!yF'RQ!w6%sO1S1t!yI+S1u!w~$hUS1vg00j:S1wO1!u?+Q!u:&!{3$xO1S1y!u:1!tn%!w>$knS1z!t?%vg00mRS1{!sq&!v|&oJQ!sk%|!{n/Q!sz&C!~,$:Q!}v$!t10lg0111S1}Q1ZQ1o!uR&S1~O2Q1N!tQ%Q1Uf0!zG&S!yb$21Q1}!s=+~!v'$2!tj$11NS22!tj-!t</20!yj%Q!z|%of2!vh&!zc'Q!zN?g013?S23g014aS24!z[$16IS25f0Q1p!xM'Q1of3!u=%26!t+-2!ss/!{C'182S27f0!uS$!{>&28O1S29!tJ29\S2:g01;JS2;!{D,!w,%M!w,'!t&%A!ul$5!v]'P!}b&F!s%1JO1S2<O1S2=!}r$2>!s,%?!yZ+g01=7S2@g01>]S2A!v;1!tS&d!|='i214hold!u=$1S2B!|P+2C!s1,D!s1,E!|y,!t$01!vP&4i222b4!s4$2S2F!s`,GO4S2H!s[62S2IO4S2J!sB1i232b8!sH$3!t;01!s^&1!tYAQ13f5f4f3O3S2Kf5Q2Kg01@AS2L!#:H&!sO%!sL&5f2Q12Q2K!vb$Ai!wS$6f6O1Q15g01BES2Mg01B`S2Nf7O1Q!s5$DGS2Of6f5O2S2P!s:%EnS2Qf0f7g01GSS2Rf5!s{$I:S2Sf5O1O4!sO%JaS2Tf0!se$3Q14!tB$U!t'$1@!s8'g01LFS2U!tY%@O3pB1!vp$V!|S%O2i241z!uC$4f3Q17f2O6Q2MQ2N!sZ$2MQ2Of5f4O2!s2$QQ17f6Q2Rf4O1Q2Sf4!t`&Q2TQ17!sP$!t\-6!t\0Q2Uf5!s8&S2W!tZ%!tW'!tC&!v;%Q!v,$Q2M!sq'?!uO+g01MlS2XQ2S!t,%jO2!sp%!ui+NHS2Y!sW/P0S2Zg01QYS2[f8O1O1!tK'!t5/g01SAS2\!w9&TgS2]!s=%VHS2^f6O1O2O3Q2WO2Q!va'g01X1S2_f9!#4,11>Q1?f8!#4x%!}\$B!#4X/L!~37!sf-!#5f'PQ1?f!s9$!#>a-!#=f<Q1U!sU%!tF$\!#5=5!#;%-Q!#:l2Q!#:g-;O!#:g4uO2Q1vQ1wO1Q!}13!}'WQ13f8f7f6O3O1O3f0Q2Nf9!z<+9f8!wn1!v,+@O3Q!xx%9!xx6Q2Y!sM-ZQ2[f;!xi;Q2\!wq$!x_$Q2^f9!xZ&!zw+!x7&3O2!{E,!t++!sL+9!s8&S2`!{E/!u@&:f9!u@5;!u@1:!u@:;!u@1<!u@?9!u@/:!zt'`!u1/!su'S2a!u4,!uF'!u1,Q2_f=!{?8<O!{?j>O!{?P>O!{?i?O!{?~!{?-<f;f:!{?,Of<f;!xs5>!xs1=!xs:>!xs1?!xs?<!xs/=!{53!x,&!{50!t++!sL+=!s8&S2b!y&/!u21?!u21>!u2:?!u21@!u2?=!u2/>!{#'b!t{/?!t{4!u5'!s{,_fA!zz8@O!zzj!sb$!zzMBO!zziCO!zz~!zz-@f?f>!zz,!xb-A!xb1@!xb:A!xb1B!xb?@!xb/A!zn3!wy&!zn0B!xq4!t>'S2c!t5;A!t5/B!yq'c!s~/C!s~4!t8'!uV&2_fE!yo8DO!yojFO!yoPFO!yoiGO!yo~!yo-DfCfB!yo52\!wB$!we+D!xt3C!xt6F!wt4E!wt0f9Q2OfFfE!xz$g01YVS2dQ1@g01Z2S2efF!ud$2MQ!s='[YS2f!s=,!t9&oQ!sR%Q!sB,!#DM%]@S2gf!vS$S2hO3!sr+Q2U!t+5^hS2i!t+7!uB%!sB,!u}'!t#&j!t#$g01`OS2kQ2R!sU%S!sq-5!t6/b4S2l!s:$gfHO1f0O3S2mO2!}j$mQ1EQ2>O1S2n!#I~$51ipB112!sj%XQ2hg01cUS2oQ1Q!sT$<O1S2pO2S2q!sl&jQ2q!#I7&!s$,Q2_fJ!|-8I!|-kK!|-QK!|-jL!|-~!|-/IfHfG!|-,!ya%efH!ya0Q2ffI!zb7I!zb%I!y\/gfJ!y\%r!z]2I!sz2i!sz7!sM$!sB-!zX'!sz&s!sz&!zS$!sP$S!sl-!zS,Q!zN+K!zN't!y`&tQ!zF%!zA1rQ!z%+s!z%:!v'-J!v'7J!v'%J!v'1K!u/%u!v'2J!v'4!sz6!sM$!sB-!v''!sz&v!v'/!sP$S!sl-!v'7L!v''w!ub&w!v'8u!v',v!v'6Q2_fN!}+8M!}+kO!}+QO!}+jP!}+~!}+/MfLfK!}+3ffL!ym7M!ym%M!ym1N!xq%x!ym2M!ym4M!ym7!sz$i!sz1^!sz'y!ym/!sP$S!sl-!ym7O!ym'z!yL&z!ym8x!ym,y!ym8!uo1N!uo%N!uo1O!ts%{!uo2N!uo4N!uo7!sz$i!sz1^!sz'|!uo/!sP$S!sl-!uo7P!uo'}!uN&}!uo8{!uo,|!uo4Q2_fR!|\8Q!|\kS!|\QS!|\jT!|\~!|\/QfPfO!|\+!yY/P!yY%P!xN%~!y\,QO!#H]%!yY-Q!yY4Q!yY7Q!yY%Q!yY1R!t1$30!yY/!sP$S!sl-!yY7S!yY&3!sK$XQ31!yY8!u/'!t6$!ye+30!ye6!uI-R!uI4R!uI7R!uI%R!uI1S!uI%2!uI/!sP$S!sl-!uI7T!uI'3!tt&3!uI@S!uI12!uI2Q2_fV!|-8U!|-kW!|-QW!|-jX!|-~!|-/UfTfS!#9d2UfT!xN%4!y60U!y67U!y6%U!y61V!sf%5!y6/!sP$S!sl-!y67W!y6'6!xa&6!y6@V!y615!y64!u5-V!u57V!u5%V!u51W!u5%7!u5/!sP$S!sl-!u57X!u5'8!t`&8!u5@W!u517!u50Q2_fZ!{C8Y!{Ck[!{CQ[!{Cj\!{C~!{C/YfXfW!{C3ifX!xL%9!xz3Y!xz%Y!xz1Z!sT%:!xz/!sP$S!sP'!xz:[!xz';!xM&;!xz@Z!xz1:!xz2!ty1Z!ty%Z!ty1[!ty%<!ty/!sP$S!sP'!ty:\!ty'=!tL&=!ty@[!ty1<!ty-Q2_f^!zs8]!zsk_!zsQ_!zsj`!zs~!zs/]f\f[!#@@5U!|E$2if\!xT%>!xf,]O!#@@+!xc$]!xc%]!xc@_!xc'?!x6&?!xc@^!xc0!tJ+!s=,!zh,!tS%^!tS%^!tS@`!tS'@!tS&@!tS@_!tS9_!tS0Q2_fb!zB8a!zBkc!zBQc!zBjd!zB~!zB/af`f_!#67+!x=$`!x=%`!z<%A!w`$!x=+Sfa!wI%d!s2&Q!$84%sO1O1S3BO!#<|0R!sV'X!s2&Q!#`o$!so'!#5J'!yJ7d!yJ'C!yJ&C!yJ@c!yJ9c!yJ4f!yJ8e!yJkg!yJQg!yJjh!yJ~!yJ/efdfc!yJ%!#ii%0!y70c!y7-cO1Q!y&6d!y&-d!y&/d!y&Dg!y&'D!y&&D!y&@f!y&9f!y&2!t;:h!t;'E!t;&E!t;@g!t;9!s=,!z=%j!z=8i!z=kk!z=Qk!z=jl!z=~!z=/ifhfg!#;}+!w}7j!w}'F!w}&F!w}@j!w}9j!w}0!sY1k!sY9!s=/_fn!xV8m!xVko!xVQo!xVjp!xV~!xV/mflfk!#:9+!wC-m!wC9n!s=-!#Gk'!t~&!#~z+!u}$!#~z5!sM,ZQ2[fq!#~z+Q2_fr!x98q!x9ks!x9Qs!x9jt!x9~!x9/qfpfo!x9&^!w`,r!w`1q!w`:s!w`1t!w`,g01d2ftfjO!#9U+g01eaS3G!sN$!~\%!s2$!~#&fkQ2NfuO1!y:%g01gJS3Hg01glS3IO1g01iHS3Jfv!s2$k5S3KQ3IO1O3S3L!td%g01kWS3Mfw!ti&!y?'Mg01m?S3NQ3L!t1'!u<$]!s\%mXS3Ofw!w5%!$NR,U!s:%S3PO3Q3N!vA'U!t/+O1!v6+2M!sH,3Mfv!sH&S3QO1S3R!s@,wO1Q3P!tk-!v?+oAS3Sfv!v?%!s=+20iS3T!s=,3Q!u7,3S!tY+!s8'T!tk,!ti/R!#6%%!sF&!tV%O2Q2d!sk'!s9'!s]3X!sG3!t8,xO1Q3Sfx!#?Z+!sa,!vJ+!v$'!s;&3H!w}$Q3J!s{%!x4'!v~-?!v~:!w{022QS3U!v5&1!$Q_4F!$]m&G!#G$$VO1S3WO1S3XO!$]k+3Y!tg+!t%-48S3Z!t%=RQ1HO!$^[03[!sn75_S3\!sn4R!s/1RQ!tj%]O!$_X23^!s{-g027GS3_!vn%!~|&!#jC,3G!y9'X!s2&!#O{,!s$7Q2_fx!#6>7wO!#6>iyO!#6>OyO!#6>hzO!#6>~!#6>+wfvfu!#V$-!{B-x!{B0!~[+y!~u+`!#3>2!sc-y!sc/!#4_3Q3Ofz!#4Z5!s:$S3a!#4Z1z!tA+b!#4]33`O1S3c!tn,zO1Q3a!#4K3Q3Sfy!#4F/Q3T!s8,3`Q!#4A-!t@'!#3/+!s8'!tM0cQ!#4A'!tE$M!uL&!#4A$!s9/!s]3X!sG3!t8,{!#4A${!#4A?!wL'Q!#4A3z!w@/S3d!#4D/!u<+!#4D:Q3U!v3&!#3^5Q3Z!sC'!#334Q3\!sC'!~S/Q3_!t{%!~N8y!~N-y!~NF!xa%d!yg8{!yg6!s:$S3e!yg2{O!#;CB!z1,fO1S3g!s@,!we$e!yv8z!yv4!s8+3f!v0-S!tO+!xd1!yv4gQ!yv+!tE$M!u[&!yv%!s9/!s]3X!sG3!t8,|!yv%|!yv73bQ!yg4{O!#;&:{!ydGz!yd?z!yd?z!yd9z!yd<z!yd-z!ydBQ2_f|!#927!uL&!#92d}O!#92O}O!#92h~O!#92~!#92+{fzfy!#92'!#8P3|!#8PC}!}g6!s:$!}d2}!}B+h!}g=!sK,iO1S3j!s@,!v-$!t30~!t3%!}x6}!}x4!s8+3i!}x0~O!}x3!s8'!tp0j!}x,~!}D%~!}x-!s9/!s]3X!sG3!t8+p+01@!}{$!s0&!}~6h!}~5~!}~<!u0+!}~?}!}~?}!}~?}!}~9}O!}~;}!}~-}!}~D!xv1!uB'S3kO1S3l!s@+!vT'!xy0!v_'!x|9~!x|4!s8+3k!x|/!t&+!y#/!s;/!xK0l!y&+!x8+!tl'!y0'!s?6!si3X!sM9!tM0A!y<+A!#?4?!{3+!yK3!t/+!yN7!uW0!yQ?~!yQ?~!yQ?~!yQ9~!yQ<~!yQ-~!yQ@Q2_!v7$!#8R6!uP-!#8Ucp+0!se%!#8XK!sX+!#8[dp+01!$^c~!$^c,!vR$f~f}!#8a1!}3+!$]&&O1!s=0!u`$!}J3B!}J;!sC+!}M/!s;0!t&4!~k$m!}e3!$]r1!sk%!$YM+!#9[/3mO1S3n!}m0C!},+C!}m1!s?2!sq0n!}m,!sf3!tU/D!}m+D!}m?!uX/!}p8C!}p?!ub+!}p>!vw,!}s9!sF-!}v8!sF-!}y2!u2+!}|7!s],!~#$!sR'!~&?!y81C!y87C!y87!u|'S3o!y83D!y87D!y8:oO1S3p!y80D!xP+D!y81!s?2!sq0p!y8,!sf3!tU/E!y8+E!y8CC!y8?D!y8?D!y8JC!y8BC!y8BC!y8<C!y8?C!y81C!y8>!#8:%E!#8::!$h}jp+01!$i$P!sX+!#8:h!$i-~!$i-,!vR$!w;$p!}R$!#pZ'!}:-E!}:7F!}:7!$i/&S3q!}:3G!}:7G!}::qO1S3r!}:0G!|R+G!}:1!s?2!sq0r!}:,!sf3!tU/H!}:+H!}:CF!}:?G!}:?G!}:JF!}:BF!}:BF!}:<F!}:?F!}:1F!}:@!xy1G!xy7!ue'S3s!xy3H!xy7H!xy:sO1S3t!xy0H!x9+H!xy1!s?2!sq0t!xy,!sf3!tU/I!xy+I!xyCG!xy?H!xy?H!xyJG!xyBG!xyBG!xy<G!xy?G!xy1G!xy<!#73%I!#73:HO!#73lJO!#73RJO!#73kKO!#73~!#73/H!w9$p!}9$!#731!z_'!|{5J!|{+u!|{3K!|{7K!|{:uO1S3v!|{0K!|;+K!|{1!s?2!sq0v!|{,!sf3!tU/L!|{+L!|{CJ!|{?K!|{?K!|{JJ!|{BJ!|{BJ!|{<J!|{?J!|{1J!|{>!xb1!uN'S3w!xb3L!xb7L!xb:wO1S3x!xb0L!wz+L!xb1!s?2!sq0x!xb,!sf3!tU/M!xb+M!xbCK!xb?L!xb?L!xbJK!xbBK!xbBK!xb<K!xb?K!xb1K!xb:!#6]%M!#6]:LO!#6]lNO!#6]RNO!#6]kOO!#6]~!#6]/L!w7$p!|x$!#{s,!|d+M!z21!|a+N!|a7N!|a9!sv/!sI+1S3y!|s0O!|3+O!|s1!s?2!t'0y!|s,!sf3!tg/P!|s+P!|sCNO!|s>O!|s?OO!|sIN!|sBN!|sBN!|s<NO!|s>N!|s1N!|s<!wz4!uO,S3z!wz0P!w:+P!wz1!s?2!wz0z!wz,!sf3!wz/Q!wz+Q!wzCO!wz?P!wz?P!wzJO!wzBO!wzBO!wz<O!wz?O!wz1O!wz8!#5m%Q!#5m:PO!#5mlRO!#5mRRO!#5mkSO!#5m~!#5m/P!w5$p!|6$!#fs9Q!yQ+!{y0R!{9+R!{y1!s?2!#5z=R!t$-!|8'S!sd+S!|84T!|8+T!|8CR!|8?S!|8?S!|8JR!|8BR!|8BR!|8<R!|8?R!|81R!|8:!w24S!w26T!w2+T!w24U!w2+U!w2CS!w2?T!w2?T!w2JS!w2BS!w2BS!w2<S!w2?S!w21S!w26!#4B%U!#4B:TO!#4BlVO!#4BRVO!#4BkWO!#4B~!#4B/!z>$!#3Q%!#4B9U!{46V!{4+V!{44W!{4+W!{4CV!{4?W!{4?W!{4JV!{4BV!{4BV!{4<V!{4?V!{41V!{48!v&1W!v&?X!v&?X!v&JW!v&BW!v&BW!v&<W!v&?W!v&1W!v&4!~6&Y!~6;XO!~6mZO!~6SZO!~6l[O!~6~!~61X!w1$p!z:$!#NA0!uL%Y!z+?Z!z+?Z!z+JZ!z+BZ!z+BZ!z+<Z!z+?Z!z+1Z!z+4g028nS3{!uH$7!s+$4!w}'5!&,a%29LS3|O2S3}Q1o!sq&\O1g02;2S3~!$oN$g02;OS40!sC&O2!xK,O2!sv'l!xs%!s|$=7S4!sM$!s5%>[S4!{g%!s7&@BS43O2O2S44!tC,!th1AgS45!t9,Q1@!zQ1S46!s71!zp3@O3!yX$4g02CJS4!uy%!zJ$6!zc&!yR$O6!v7%g02CdS48!sB&!sg$S49eQ49!}Y,\!|3+<Q47Q1<f0O2S4:!si$<!sN,!%,%&f0O3!s?$!sE1_!sE/!~t%a!}N1f1!~dgbO!~dSbO!~dlcO!~d~!~d1`!vs$p+01^O3S4;O1O3i263Cw0pB1126f1!wI3^!u_&S4<g02EKS4=O3Q3{g02EkS4>!uI$g02GQS4?!ue$]Q13g02I7S4@!t>$Q1BO2S4A!su$!xd%3S4BO3Q!se&!xI-f0O3i271a!uF$7g02J`S4CQ1:!u6$Q1]Q4Bg02LKS4D!s9&3!uL,!t++EQ4Bp+01ZQ!~8/!~z%2U!uO'!s0+!#MZ$1oQ1og02N7S4F!wZ$RQ1RQ!&3o$O1S4GQ1oQ4FQ1jQ2f!sa-S!s2+O2S4H!}X+Q1BQ3|O2S4I!#3>+`O1Q!#39&Q!#34$`!#342S4J!#371Q1BQ!#33%!s1$!#3/&!s3$!#3'%K!t0-!tQ/!#3#AL!#3#>O2!t{$!vQ7O2!v,$!ue'3}Q!u++!#4^'`O1Q!#40@!#7+$!#41'NTS4MQ1QQ2pO2S4NQ2XQ1@!}T$S4O!#8%%2p!#7z$1@Q2q!#9m&!s+%S4P!sK&!sY%Qg02O<S4Rg02OXS4S!t&%f1O3!|9%i282H!z,%8S4TQ4QQ4R!t6'!t'/!sF$UQ!tl&!xa$_O1O2S4VQ!th,S!x>,!to&o!sV,!%/@%!t~1W!tA&!ti&!sO$bO1!tp,!tj'X!tj1o!sU0!s~0!sU$Y!xo$5!#7Y$P<S4Zg02P\S4[!}g$QHS4\Q!s3'hS4]!sP%RFS4^Q15f2O2f1Q!s2%3O2S4_O4g02RdS4`Q15!s^$SBS4ag02SfS4b!s;'TQS4c!#6:$g02U0S4dg02UPS4eQ!sL&Q!sG'Q!sB$V4S4f!tM%V_S4g!u,$GO2S4hg02WBS4iQ4hO4Q1]O7Q!sm9Q!sh'WiS4j!zC$j!s7%XLS4k!s1&oS4l!sB$!t+$m!sJ%Q!sE$Q!s@%1jO2S4nQ!tT&!$ln%2S4oO3!s;'R!s;+pO3O3!s`'@O2S4qO3S4rg02YRS4s!s~$hQ4h!sN%iQ4r!u=&O7g02Z5!uA,dO2S4tg02ZWf0f2!#;~$Q4=O!#Me$<g02[If0f2O2Q4=O3dg02\!xP%@f1O3O4S4ui294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#94$<i2=4__x!}C%=i2>4__x!#>\$>!yc+!#6C$f0f0!#63,Q4FQ!#5t,f1O2f!#4P%!v3$vQ3~!sY%O2Q4v!zk&12<!s+$=!s+$>f0!{5,!#6^%b!#3x'b!#:J$?7__arith!u6$?i2@7__sat10!s7$@i2A!s7&1!s7$Ai2B!s7&2!s7$Bi2C!s7&3!s7$C!#8d/]!t?+]!xO%w!uZ;!tp&]!#8P,!sY&xO2S4y!#5`&!#8H,_!#8H4_!#8H4z!s`'K!s]-!#7KL!u84{!#7N%y!#8b,7Q3|O2Q!t:+!#9\+7!#9\+7!#9\-7!#9\%!tb-!su/!#9Y?!#8MDe!#EC%_!#EC$[!&CC$!wC0!u5/6Q4AO1S4|!u=%!w#$!s9&}!w$/!s:$O!#HV>Q4|!ug+4|!ug-4|!ug'4}!tH,4|!u`_Q!wR8!uo'!wY<!sG+!w`+!s8,!wg,!s:,!wn=!sJ,!wuc!wd548!wH&~!u_1!#JH$!{N$!sa9Fg02\TS50Q!|H$51Q!si051!si3S52eQ5!sp%!}o$g02^;S53Q4EO1S54O1S55Q2UQ53Q4BO1S56O1S57!#4_150!~'/Q56!~%&!s0&O2Q48g02_^S58!sn$!sF$3~Q57Q55O!#A6&!so54!so+4!so+Q58!tm$!u~,18Q4EQ4BO2eO5O5!#L6$Q4EO2g02aAS59Q1Bp!#FY14O6pB012!#NK$<Q4<g02boS5:O3g02cO!sR$Q!#|\$!s_$]p+01QQ4NQ4PQ4TQ4UQ4VQ4WQ4XQ4YQ4ZQ4[O1Q!#>J+e?S5;!#:2%!#>#$Q4a!#<`8!#<w=Q4qQ4i!#;`&KO2S5<!#=WFQ5<!s^-E!%%n3GO1O1S5=O1S5>!#Hf%5?O2!#<D'Q4tQ4u!#;F$!#;:$!#;1$!#Uo+1K!xw&KQ!s`$2f!#93$?!#99$!#9-$!#8{$!#8p$O6g02e]S5@g02f7S5AQ11Q1!$js&!#L4&1DQ1KQ4;O2S5BQ!#L|,p!#N9'f0O3S5CO3!#WO%O!s<'2S5DQ2Mg02fQS5E!x4$!s=%F!u/'KQ2Sf0O1O2S5GQ5@!#Xr&!s;$!#KJ,!%65&0O1!{R$K!#@a$5HO2S5IO!#XG'i2D2r'!yd$DO2Q!uK:5Bg02h:S5JQ1:Q5C!%Ve&!t}$Q!tl&!t>,KO!#f{&2f!&^=&3O2S5KO!#I^+D!{z$5@Q!vg@!vV%a!v[,O3S5LO2S5M!v{3!sK%!v{%N!v{1`!vd%O!t|$E!w5-P!s8$!vg;_!vg$!vM/!vGDMQ!vB&N!vB+!tD%PQ!ut3!#RO%!&g'/!#W]U!%W&P!sX+!#W]h!%W0vQ5LO5O3f0!y0Gb!xh,!yy%Q!y,3!sH%!y,%R!y,1a!xs%S!y,,!y?&T!y,@`!y,T!u$/c!tc,O3S5UO2S5V!u'3!sK%!u'%W!u'1b!tq%X!u',!u=&Y!u'@a!u':!zD&d!zDbe!zDTe!zDmf!zDxUO5O3S5Zf0!x?Ae!v^$!w|$!zA%[!x<3!sH%!x<%\!x<1d!x&%]!x<,c!s8%^!x<@c!x<4!to>f!tR,!to%_!to3!sH%f1O3S5`!to1ef1O2S5a!to,d!s8%bQ!#:1-!#AM$!t{/1!t{+d!#:-,1O1Q5H!u,/!z=$h!z=bi!z=Ti!z=mj!z=w!w_%g!wd,O3!zN%c!#qk$!xW7h!sY,!xW%d!xW3!sH%f3O3S5e!xW1hf4O2S5f!xW,g!s8%g!xW04!xW44!xW+g!xW-4!xW4!t7'if5O2S5h!t7,h!s8%i!t705!t745!t7+h!t7-5!t70!yf&l!yfbm!yfTm!yfmn!yf}kp+01j!wL$!yf'jf0!w_&kf7O2S5k!w_,kf8O2S5l!w_08!w_48!w_+k!w_-8!w_2!s{'lf9O2S5m!s{09!s{49!s{+l!s{-9!s{-!xZ%20!xZa21!xZS!sX%!xZh!&~-$!xZyo!yb$!zZ%!xZ&nf0!wK&nf;O2S5o!wK0<!wK4<!wK+o!wK-<!wK0!sg-=!sg4=!sg'20!sg-=!sg+!x2&4!x2b5!x2T5!x2m6!x2|2!s'$2!z2%!x2&p!$b5%!w7$?!w74@!w7+3!w7-@!w7,1!&x&$:p+027!w1V8!w1T8!w1m9!w1vS5q!w4&6!y/$!zN$O3S5r!#;~'!s@&fAO3S5sf=g02i`!sN$fAf!&:<%!wH&!&ek%\!sl%1!sB0!&fR$2U!sB7i!sB%i!sB5g02kMS5t!sG$5t!sG,!sD'm3S5u!sD%u!sD+O!#DF0!ti%B!ti+5!ti4B!ti+!sB3i!sB%i!sB65t!sB$!td%5!td,Q5u!s?%u!s?+!#7Z/9!z4S9!z4T9!z4m:!z4n!yg&8p+027fC!~4%!$6F'2\fD!wj+7!wj4E!wj+8!wj4E!wj+8!wj4E!wj+8!wj1E!wj+8!wj/!tA-F!tA+9!tA4F!tA+9!tA4F!tA+9!tA1F!tA+9!tA'!y'&=!y'S=!y'T=!y'm>!y'u<p+02;fG!y'3UfH!wL+;!wL4I!wL+<!wL4I!wL+<!wL1I!wL+<!wL,!s{-J!s{+=!s{4J!s{+=!s{1J!s{+!s?$!xG+A!xGSA!xGTA!xGmB!xGu@p+02?fK!xG3ifL!w-+?!w-4M!w-+@!w-1M!w-+!s?$O2g02nX!u}$fNfB!sm/!#nQ,!&\W&!&\`&!#zb02!#u{$!#>y$!&zP&!~g/N!zA+A!zA4N!u<+!sB+!#k+$!tD,d!s2&!t</!s$'fG!#KH$2CfO!#E$+@!&YU%!s80f!s8,!tL&!&Yi+p+02DO1O2S5v!tS0U!sm4i!sm3!&AQ$P!u>$!sB'!s}%^!s}-w!s}&kQ2R!sS%S!so-!&,C5p+02E!&,F%5xO2Q2XQ5x!&,F65!&i}$!s1$w!$s[=2G!|[SG!|[TG!|[mH!|[uF!vs$fQ!|[+!yC+!&\z2f!&[?&!xT/efS!zD$!sB'!yS-!$1E$5y!yS2S!yS4!s}6!&cZ$!sB,!yS-!s}&z!yS/!sS$S!so-!yS:!&{2&5{!y2&{!yS8y!yS,z!$p;;!v4+T!v47T!v4%T!v44H!u5%!&i1%!&Zk1!sq6U!sq%i!sq1^!sq-}!v$/!sS$S!so-!v$:I!v$'~!u_&~!v$8|!v$,}!$nA;2K!|SSK!|STK!|SmL!|SuJ!vq$fU!|S3f!&]v6efW!y3%W!y34!&xv$60!|A2W!|A4W!y?7!s}$i!s}1^!s}-1!y?/!sS$S!so-!y?:!&yx&6!x]$XQ62!y?760!y?+6!$kH:!ux/X!ux%X!ux4L!ty%3!ux2!sO&MQ!&[g4!sq$i!sq1^!sq-4!ul/!sS$S!su,!ul;M!ul'5!uK&5!ul83!ul,4!$j&92O!|'SO!|'TO!|'mP!|'uN!vo$fY!#C51!xw%Z!xw%Z!xw4NO1!&rO3[!{n4[!{n7[!y$%[!y$4!&y,$66!y$/!sS$S!so-!y$:!&y0&67!x_&7!&E~>!t<+!y7,6!$h,7!uR+\!uR4\!uR1!&\J,!t^&O2S68!uB/\!uB%\!uBCQ!uB'9!tj&9!uBCP!uB18!uB2!{Q&S!{QSS!{QTS!{QmT!{QuR!v|$f]!#8V2U!&_W+!xM+_!zy7_!zy%_!zy4!&x&$6!&ig/!sS$S!so-!x]:!&x,&6!&ij%6;!x]C!&x006:!x]4!u>-`!u>7`!u>%`!u>4!&tr$6!&j+%!&]H$!u-;U!u-'!&iw%6=!u-CT!u-1!&iz-!zc+W!zcSW!zcTW!zcmX!zcuV!vz$fa!zc3ifb!x97c!x9%c!x94!&w6$6>!zQ/!sS$!&\E'!xI=!&w9&6!&i]%6?!xIC!&w<06>!xI2!u&1d!u&%d!u&4!&sl$6@!u&/!sS$!&]e%!u&?Y!u&'A!tR&A!u&CX!u&1@!u&-!zK&[!zKS[!zKT[!zKm\!zKuZ!vx$fe!#>[5Uff!x5%f!x54ZO1!&pj0g!x2%g!x2C!&vR&6B!wZ&B!x2C!&vU0!tS/!s@,!zC,!t\%h!t\%h!t\C]!t\'!&jR%6C!t\C\!t\<\!t\0!yu&_!yuS_!yuT_!yum`!yuu!v9$]fi!#5B+!wg$j!wg%!&al%!&pB0!&aN%d!s2&!&j16!sI&X!s2&!&j1+!s?$!#4?'!xd:a!xd'!&j4%6D!xdC`!xd<`!xd7c!xdS!$F3S2!$F3l2d!xdub!w,$f!$'/%!$kI$!&o_1m!xT-m!xT9n!xT-n!xT/n!xTG!&uf&6!&nM%6E!xTCc!xT<!&ul119!vy%p+02f!xNGf!xN1S6F!xQFf!xQmg!xQue!w&$fpO3S6GQ2RfpO1Q6Gg030FS6H!sI1!v16!$GH3>!sk'1SO2O2S6IQ1<Q!%%U+NQ6F!sL&q!sL+f!%%Z0!t44h!w?3J!si&s!si&S6K!%&%-2!&su1f1!wjA!$Am@!$1z-!$R61cQ2RfvO1O1Q!+9^4!xIO!$BL4S6L!u}'mQ1nQ1oQ1qQ1rQ2RfuO!+6U%6M!w<%!+8t+!x}T!xw&i!w-$ft!%5Y$i2E3Cgz!|r$E!%%p+!w_4g!xm8r!xm-NQ4=O3g0320Q6JQ6K!wl%!#E>$<Q6J!sF$!s4'K!s4$O!#E_'<!t?3!$G92!sc-!tJ%t!tJ&!s@%!x|%k!w{1!xo6j!xo`w!xo:!vy&j!u/$fu!#Bz/!uP4k!uPCw!uP01!$t_&!sI'f1f0!sC+4Q15f2f1O3S6O!$||%6P!s>&!#6O%Q!sa,2f1!sa&S6R!%:H%6!&ju%!+IQ$S6S!s>%g032S!t:%f1n20!vI'1!vJ$000i2F1m!z%$Fi2G1n!s1$G!t~&6P!yi$F!s+$Gf0Q2R!&Yz$Sf!#yB+!s:+!yN$33S6Tp+02op+02nfzQ1Zp+02e!%$='!&Sd$S6U!%$:-!&W6&!%$7/f|O!%$446V!%$41f}!%$156W!%$17!&O}%2!%$-/6X!$hb0!%&5+3!$P`$!%&2032!ty6p+033!t|5!%&/434!t|5!%&+:34!vH%Y!u#1!$jH2Q!$jC1g034aS6Z!$jHU!$ib$ZO2g035ES6[Q4qO!$iF%6!$iF;!#L'%ZQ1@!xr$5lS6\!#?f&!$iG@i2H!${J%4!s7$Hi2I!s7&5!s7$IO6Q5A!+={$!|N&!$Q+'!~x53!+E~&!+E?&[i2J2s!w-%JO1S6]!#3753!s`$!zs$f{O3S6^O1!$Qk-f!sB,!$Qe'N!$XW$!%Xp,!+GL+3O1S6_!~L'5Q2Y!sS%Y!tp&!|I,[!s?%[!s?+!#@z$O2i2K2s!#8Q$K!$`a%!uxJ!$J6&S6`Q!ud=1!t@$f|O3S6a!ud6!sB%!ud5!uM<1!uM;1!uM/!uG%!#86$32!#86:6`!#8#X~!#8#:6a!#7q&!v`G3!v`+b!v`>!s'$2f~O3!v]7!s?%!v]M3!v];3O!$A~4!u3?4!u3+c!u3>4!u8'!%XM%!u6/1!sB0!u9,1!{V51!{V-d!uP01!uP+4!uP11!uP+!$DP,!y#&6!y#;!uT+!$MG&S6e!y9Xp!&Cu%!#>=<35!v>'1A!#>@-!w:?6!td+f!w:>6!t+'!&@v$!w:03!sB0!w:,4!w:54!w:-g!w:04!w:+7!w:14!w:+7!w:/!t0$5!t055!t0-h!t005!t0+8!t015!t0+!$CI'!xB&:!xBD!$GJ&S6i!xB\G!xBA9!th$p+01E!#Xa+!+LI'!ur/8!ur-j!ur08!ur+;!ur18!ur+;!ur,!s|19!s|-k!s|09!s|+<!s|19!s|+!$AR%!vn&>!vnD!$E5@!vkFK!vkA=!tc$p+01I!vk+3NQ2aO1S6l!uT0<!uT+?!uT1<!uT+?!uT'!s]-=!s]+@!s]1=!s]+!s?%!v1%B!v1DA!v1cO!v1AA!ta$p+01M!$B<2!+BE$!uD%B!uD1@!uD+C!s?%!$Xc+3E!u>8D!u>cR!u>AD!t[$p+01PO3!#4I%A!s:/S6mf=!tw3!t::Q!t:2S6nQ6m!s|%Q1afAO1!t%1og036IS6p!sD$!sB-4!t@3!#Cb$_f0g0381S6q!#;z%g039[S6rQ15g03:;S6s!t[0!s@$Q6s!#TF$!s>&!+bb$1Q4ZQ1!$U{$3S6t!#@<'0S6u!u>$!u,$_fAQ1`O2S6v!u31w!uO&6uQ6v!uP3xQ6p!s@%!uL?dQ1f!t3%Q6vQ!uK$!sr$!u,,!u&%P!uB:P!uB:yO2O2S6z!xK5Q!s;&g03;ZS6{g03=DS6|!sK$!z$&@O2S6}O3S6~g03>nS70Q!sr23{!#;e'!#:s,Q4@Q6zQ1eO2S7!v/%Q!so$72!%Y#23F!%Y#%!w8$7Q!%Xu&3EQ1]Q72Q4D!s4&!ze13BO3S73Q72p+03?!%Xp&@!|o$MQ!%G2&3CO!%Dx&!'zC%!%<&;!sJ,1@O2!%;6$4@Q1_Q1_fB!xi$Q6qQ1`Q!y9%!uU$!sV$!%F5'Q!t;'3!&f6%!t7;!sF%!#OQ%!sR&f!%VD/!%TQ/P!#QB5!uF'!%TN3R!#QBF1S!#QBL!%ze$!#Q?2!#S=9F!#S=6G!#S=9H!#S=GI!#S=MI!ty5p-0!s%%!y7$!s%=6rQ4[g03@\S74g03AHS7!%Vw$3B1S76!s1&ZQ!%T$&77g03CCS78!sA%ClS79Q!s%7g03DKS7:O!'@$07;O1S7<O2S7=O3Q!t<$Q!st$Q7;O2S7>!s4':O2S7?O3O3g03DjS7@!sT'?Q7>!s<$EVS7A!~M$7B!uB%Q!sL'g03FBS7C!s1&k!s-%GL!#cK%S7D!sk$Q7?O3Q7AO2S7E!si'!sr+!s8P!seY!snG!sJR!#X~%!#H$$!s$1S7F!s=7!s$'!#YY'4]!x`$!s+-!#Yk%f4!s<'^Q15f!wj$Gf:!sE'O4O4f2!sI07O2S7Hf6!s5&9O2S7I!sN$1!t/8!s^'8O2S7JO4f3!t',S7KO4!#[>,GjS7L!#[#8!%FwV!%\A-nQ4pO3S7M!%\%%3XO2S7NO3Q6[!sP4!%\K$HO2S7O!%\['3VO2S7PO3S7Q!#\C%S7R!thYo!tD$h!sm+Sg03HNS7T!s[7f<O6O7O7Q3K!#9k$!vB;!%IDD7N!tA+U!suBg03I2S7V!sB6!t65g03IVS7W!uV'!vO$5=O2S7XQ!#_m%S7Y!tI$g03J6!s|57WO5S7ZO6S7[!u`C!uwW!x3&WO2S7\!tb,]!v,&^!tB+!x?:!wb:=O6Q!#c2P!u}&S7_O6S7`O7O8!xHD!%O][7P!x_+a!u9;>O6S7b!yvb!|Q&!%em&5!%$U$!|M$6[!%fB,!$72$7c!te&!xXZ7_!wu,!td?7Pg03JZS7dQ4n!#g0&8!xYC!u_AhQ4iQ4o!vv+e!v7H!#3h-!%id&7MQ4q!#7N$qO3Q!%hs%oQ4hO3S7f!%hv%!s`17Q!sU&!uD'7O8O8S7gO8!s$'!#i_:pB012<!s+$=!s+$>i2L4__x4!s4$Li2M4__x5!s4$Mi2N4__x!%X4$Ni2O4__x7!s4$Oi2P4__x!,%H$Pi2Q4__x9!s4$Qi2R5__x1!#@t$Ri2S4__p!#g2$Si2T4__p!#DN$Ti2U4__p!#G]$U!#@rJ!#Sq'!#Ee&f2O2S7hf9!#F&'1jf3O2S7if4O2S7!+^#$Q6Qf:!#X,$dQ1Kf:O!%l>%Q1>f7!#JM$5:!#t~'9Q1@O3S7kQ2Mf?Q7kQ!#m'&!#By&!#Hr%1@f8O2f@!su&5Q1of<!s9$!#us+;!ss&lQ2Xf;!'ds-!sj$f7!+z1$!%l399!#IF+!tt$3~f8f7!#Hj,!sS/:O2f;!sR+!#Eq2!s+D!%ly1!s+$L!s+$M!s+$N!s+$O!s+$!#v]$Q!s+$R!s+$S!s+$T!s+$U!$E;$!#FR'Q3B!vA%!&4B/3!&hM0!#Y>+ip!&9J&i!#G;&!$Un-fp!&9x+d!s5,!#Ka%!#Gi%!#Ke&!s@%!$1++3!&g^%e!ti'!#WF$KO1!#{e$!s0$!u/,!sz+!t6/U!s003IO1fwp!&n<&]p!%Po%!$rL$hp+02HOD!#sS@!#sH$!#s=$!#Of/!%,,'!#M[$S7m!#OiA!&Xn%!xn$S7n!yL'!sk,!t#,O2S7o!#OK=!'3F%S!s2+O2S7p!#S^$7qO!%go&!ta/7n!|c$!%i`$e!%m0,fA!%q-0f!%m'C1e!%k2+e!%k'-e!%j|+!+q[$!t?-!%m/^!v&$!uNG6!#S^%!#X9$1`Q!#WN$!#V-%rO1S7s!%o{-!s9%t!%o{/7r!uvC7s!uv+7s!uv-7s!uv'7t!tc,7s!urZ101!urE48!u#'!sO048p!#`i$p+01Y!,7S%!zx1Q6}O1S7u!#Wa?!sK$!z%$!s0&!#Wd$7!%l['7u!zt/!vw%7p!tN,O2!u0+!tN$Q53Q73O1S7vO1S7w!s9'2O1S7xO1S7y!t_A7x!t_'!s0%!%mU'72O!td,yQ7wO!#Xu:Q7v!sj+v!sj13O!%nA07!ti$!%nA,eQ6~O2S7zQ59!s4$!#]L$Q6}O4O6!#\h%EQ1:Q7zO3eO:!s9/!#cV+dQ1fQ6xO5!sJ>c!#`%-S7{Q1gQ6w!sY$!sW8!sH&o!s{@bQ6nQ6m!sJ&i2V4ECk!#>F$Vi2W3EF!s3%W!$1V$!$1T'1012!zX&i2X1H!sK$Xi2Y4HWb!sY%Y!sY=!sT'Z3HC!sS%Z!sSE[4STEP!s4$[!sTC!s+$K!sL%i2\1xn201!sQ,12\!u/$]1epB212]!s+$E!s+$!sb%Ei2^2_!uM%^!t<?!s^%012E!#@6%6N!#@/%!$D9,i!$=CCiO!$=C37|!$=C;t!#e\%S7}!$=CS!$98%hp+02gfsO3S7~g03KAS80!$A6'jO2S81Q!s@$LeS82Q1j!s\0!#Az$0Q1!'LN&2!$,p$!#<9$iO1O3S83!}o&!%0g'!}G%!%^D'!#:d02!$OZ%S!s2+O2S8!#i8/2ng03NO!#z>$!,TT$3P5S85!,TT&!#{-&2lf2O3S86!#{B&g03QX!s?%4O2S87!sF%8g03SAf4!s[,4!#h8<f3Q85O2S89Q!sf':!#h422o!#h482nQ1]Q8:!#h4$2n!wL&m!tE$p+02kO3S8;Q8!sS$h!#h4:2l!w&$f3!vI%!#5m;!sG'S!s/%!#h2&f4!u8$!#5m&!so%!t$,!#5x;!sF+!wd&!sR&!#go9f!#79$!$<$-!'oa'!$;--!$<R$8<!#en?f{!#ekI!'m10!#gc@2o!tI%=!#gf20!tv6p!$<R&!tv1S8>!#gi52!$=~58?!#gl;2!u&5S8@!#M{J!s%%!#ba%4!#f#&=!s/'6!s+$7!#eI+O3Q!#fN/!s/%!#fw$!#gg$<!#;z%7C!s;$DQ7=O3S8A!sb%!#ft$8!#ft2Q8A!#fP,8C!sE&!sN+!s8Q!seY!snG!sJR!#fP=!s$?!#fM8^Q15!#4$$D!#f%'!#eS&6Q!#er7!sK1<!sj&<O2O4f!s~1;O2S8Ef<!#g7/3!sI&7Jf7Q7GO4O4!#fE+!#\+]7MQ7OO3S8F!#XG3nQ7PO3Q7XO3S8G!#\'JS!#_?w!#gS7RQ5!,DF&!s8+3!$p;$8H!#^C$!u-,!#_Tc!#fL$8H!v#K!#fDHQ!#f?11XO2!#dX'8I!u2&ZO6!#ev}]!tA,!uQ1!#emP?O6S8J!#epQ!uY&S8KO6!#em~iQ7X!xy+!u69@O6S8L!#ejg7c!|J%!#e]+Y!&6d'!x7Z8K!#eUIXQ!#ePP!#d{W8F!#dp&!#db98G!#db6!s$1!#dcL!s+$L!s+$M!s+$N!s+$O!s+$!#Jc$Q!s+$Ri2_5__x1!#GE$_i2`!s5$!#@c$`!s+$S!s+$T!s+$U!#=3P!#C%$7hf3O2S8M!#B3'!#8Z$Nf!&@g$6O!#d_5=O2S8Of<!#GO,f6O2f7O2O3f>!#D-%Kf!&Qi'Q1>f:!#dQ3<!#c\$8PQ2MfCQ8P!#dQ=;O2fDO!#dQ,?!s9$!'=k'f>!ss$Q2Xf>!#dN49f:O2S8Q!#En/!#c|-;O2S8Rf<!#E>$!#dS%:f9O2S8SO!#dV08Of>!sN+O!#dOR!s+/!#d[`_!s+$`!s+$!#dg;2!#dg;4!#dg-S8T!#dj,Up!'vw%!#Y#$2!#e16!sE$i!sE02!#e1,!'|3'!s5+!#aG%!#E-%!#C6$U!sE/S!s0+!#e@,!#JL%e!uB'!$Ne,?!s0'!u`,!t1+Q!%yt&f!s,%!$Ds$!uE+f7f8f`fop+01Fp!'E'%2>p+02Qp+021OH!#eBX2k!t<%!u\$S8V!#Lw>!$^G%S!s/%O2S8W!#e@,f2!#Ln'k!ss%X!#Lq=!$yS%S!s2+!#TY&8YO!#]l&!t\/8W!#a,+85!#e:-3!#e:1!wG%!#bB=85!#bB'85!#bB,85!#e:,3!#e:-85!#e:_!v#$!uNF16Q89O1S8Z!#dw-!s9%[!#dw/89!u[DZ!u[,Z!u[/Z!u['8[!uW-Z!uW~Q48!u#'!sO048p+02m!#dw$B!#dw,Q53Q8;O1S8\O1S8]!s9':O1S8^O1S8_!#cO@8!&oD&!s0&!#bc'8:!#cO+8_Q8]O!#cO;8\!sj+\!sj1;!#cO18;Q8:!#cO,85Q88O2S8`Q59Q85f3!#X2$!#cK'2nQ1:Q8`!#b&,!s9%1vf4Q86O2O3S8aei2a2H!$ks$ai2b2Ep!s2$b!s+$D!s+$Ki2c3msg!s3$c!x<$0Q11Q83Q84Q8a!#7f3D!s+$K!s+$cQ1lQ!#^Y5pQ!#]U$!#^Y&!s'%!#^^8!$y3-lQ!$uk5!ss'u!ss0!$up6!$y]1!#`c0!+kR6!t8:w!t80!#`t$!s:'!tD:!wJ/!$z5/!#a59!#\a/fx!$w<&d3Chk!vy$d!$w<+!u>1k!u>Mv!u>6v!u><S8bQ4=O3f3Q1w!tf%wf^!#\7+!+\n$!#\7-!#l\%!#\70yO!#Z<3!#\42z!#\4A!#\t/!#\$1g03TnS8c!ub3{!ub6{!ub-S8d!ue%!t1&d!s1+1tO2S8e!s4'!vd4}!t$6}!vd3!ug28=Q8>Q8?Q!#\-&Q!#Ed4!$qK2!#Vg-!#W?,!#VT$6O2f6!#VQ/1!sF05O2!$=}-O4S8f!#V^C!#TyehO3S8gQ4oO3S8hQ6[Q8F!#NgA8O6O7S8i!#T1s7P!#T%+j!#T%+S8k!#NsY!$:A[9!$:AS!u#&!#SL$S8l!#P<H8hQ4i!w8,!#NVi!#Mx%S8m!zz<!#M740O!%#K$8MO3f6O2S8n!#Lw+5!#Lw+S8o!#L,%7!#Lz%pQ2Mf:Q8p!#Lz3S8qQ2dQ7j!t5,5O2!t+%r!#KK9!#K#H!#J[%S8sf0Q8TQ8U!#H5M!#IT/1@O1f`!#G|+O;!#GmLi2e!$zY%6!s7$eO!$8X$d!vX&8b!#tl4mQ1yQ2I!#96%!#nl$fwO3S8t!#:\-xO2S8uQ8tQ82Q1x!sR04!#9#%8uQ!-Ck$S8v!#<v0!sE%!st$x!st&!sQ&!#<Q1!sO-z!sO6!#{+$!#r}$!#;\2{O1Q!-=h2Q6^!#;N$f3Ccm!wj$f!#;N+!t;-y!t;1S8w!#:Y$6Q1{p+02ofzfaQ6UQ6VQ6WQ!%'71!#944~!#825~!#94/x!#8v%y!#97&xO2Q!#9+<p!+De&!s{1!s=/!s~%z!#955S8{!$Xl/!#=5%|!#p/23!#<n,!%'z/!sj$}!#ox55!#ox6~!#ox;5O!#ox490Q8mQ!|G$!#Sg37!#Sg/91!#Sg2!$_='35!#Sg6!sE$i!sE0!#Sg-!+F,'!s5+!}M&!tu&!#HY$U!tW'!}}%7!}}+5!sV/!}}&!sj+1CO1fcp+01Ip+01N!}}O!}r0f!}r'w!}r,:!$b{%0Q1|Q2G!}r&!%4^&!$e2&!s:,Q6{Q6|fz!zG&!|h'O2S92g03U_S93Q3~!#B%%!~K%94O1S95O2S96O3S97g03W?!~Y&!t9+4!#3R-30Q1yQ2FQ97!zs%Q96!|f'97!#3?+!tc&96!#|~$15Q9!w{%!~<-!-OW=Q!-OR&Q80!uH&|!u++8!s-&9!{y$S9:O2Q1NQ!-OV/9:!xJ'vQ!-OQK!t;,}!t;+;!#3:%!-OiLQ23Q24Q10Q!-OZ4!t0,~!#4<'!t,,!t/+2Q!-LeB!$hs%!%2R$!xj&{!#FA-!u3$<O2S9=f0O2!%N,&0124Q6{Q92Q94O2Q1!td'9<!tX,Q15!$$N&mQ98!~=&!sy%>O2S9?Q!#dH%jQ1of0!v</4g03X!s\$1x!#I~+|O1O2S9@!#J%/}!#J%6~!#J%4S9A!$g}5@!#4E59B!$h$;@!tP%C!#4H2D!#842!#6\%S9E!#7\&z!#7\CC!#7\8CO!#Ih?S9F!#7Y/!%<7$9G!#7Y25!vF6p!%+@$!sy5H!#7h57!vI7I!#7h;7!tV%J!vI3K!%=jB!#qJF!%=T%!yb$L!$TL&9M!'#m<!w<%!sV$N!%=?B!#6`5!#8`,9!%iG%9?Q9!#hi$!z^+!zI$S9O!z^0~!w>-!yO0!w/$P!zR6A!w/7Q!zR<A!#;q6R!#?]@p!+VI&!z,5B!z,-S9S!{,&T!ut'S!{,DD!s~9D!{,C!$0i&1x!#UC$9!'Je&9>O!#U'<1x!#U#?!#3p$V!v;/!|<0!zd$!|938!|9:9O!#V_Bp+03:!$r]M:!x&5!ws$!vS'G!#7''W!uA$!uL'WO2Q9V!wL-!sW'I!#8_&!uo%X!t|1!#Ml2!#U_>!s+&_!#U3-f2!s2-1!$lJ,9Y!#UIw!~J%!$jY'9Z!#RU:5O6S9[O7S9\!$&>to!#U3'9]!#U3,9^!$&9|1I!$&91S9_!#UhY6!#UhS!u\&O6S9`O7O8S9a!#UkH4n!#}g,hQ4n!#}\+!#UvV!#|^&!zs2!#zE'0O2f3O2S9b!#UF+2!#UF,9!,4P%f4!#UF$9dQ2Mf7Q9d!#UF'S9e!|0'S9f!s~$jQ26!|D2!}T,!#U84!#T~%!#KZ6=!$^+0XQ9X!}{%!%:[,?!s0'9Xf;p!+,1&TO8!#:ARi2g!#U$%7!s7$gi2h!s7&!sr%hi2i!s7&!wC%i!s+$XQ99g03Z^!#BK%!w&1Q1r!$K|$!#4%&f2O2S9g!#5S%!s9%1!#cW+r!%ZO$!vr,hQ9g!sC,3!'Pn$!sC%g03\J!%ZN%0!%ZN6!xm$G!s+$!'iV$5Q9h!w5$G!s+$7f!#dT+xQ9OQ9PQ9QQ!#;B19TQ9!%'y05!#8B66!#==-J!#83C8!#83M8!#834!#7/B!#6ND!#5?D!#4ND!~6-9Z!}Yo9bQ9cQ!|_&@f3!|^i:!|^3!#;9$FO1!#AF/F!w5%!|t&:!|t+:O1!sX,fFp!+Ez&Q!|{UO3!|J'@Q9AQ9BQ!#Ix19EQ9FQ9GQ9HQ9IQ!#FsF!#7{89M!#6q@9L!#G5+2p!'GxI9N!w_$x!sX%2!#G6U4O6!#6'$f0O2S9iQ19!#T5$p+033!#T:<!#3E$j!#So2f!#Y:'!#SnJ!yj%!#SN^f4O!#S1U2p+031f2O3S9k!s7$Q9kQ!-wA2!sP05!ut,1O!/#Q/p!$06&@O2S9lO!v0&!s=&!#6G$O2S9m!#dR0lQ!v`%1OQ6b!s[/3!vh,!#z/4!tO$4!tO+6e!s`/5!v-'!#yK-37!wH1!#dm$!wf<6f!wf/6O2S9n!wib7!wiJ!%Vu/f6O3S9o!#fM$j3CwspB112j!#zu/!v+$3!v+,c!v+/4O1f!%V9%S9p!#f^$<Q2!x@$5f5f!,Ep&2U!#Y&$p!,/:$!#e=/xO2S9q!$3#%S!s=/O2S9r!#bm'3O1O3eQ!'}X%!#Y;$q!#Y;+S9sO2!#@U'9sO3S9teS9uQ9t!%Ai/!$r=$9v!%Al2C!s>%w!%Ao5D!#UP6x!#QG5E!#QG6y!#QG;E!#QG6z!#QGDFO!#PG7!s='!#QG${!#QG%|!#Ly&{!#QGCH!s~9HO!#QGA}!#>t/9!vg%~!#>w2:!#P;9;!v|6:!#?16<!v|6:1!#?4;<!v|6:2!#~&K!#}3D!#{fD!#zuD!#y=J!#JJ$8g!%/6+9L!$XL$!#yS{!vH<8nQ8oQ!#xG$1oQ7iQ3~f4!~$%:3O2Q!#xHh!#@h6>!#n|/:4!#n|2J!#35'<!#n|6!&y3'!sE,!yN&fp!+io+d!s5,!#nL%!ya&O!#Ad+>O!#Ad&>!#n|'<!sV/!~A&!sj+1JO1fjp+!+R7%U!#n|Ti2k7heq_len!s7$k!wF&!$:+'9!$z#$2S!s0'!$B,0!#t:&S!s2+O!#oy'!,KX$<Q9p!#oy$6Tp!%im'f5f4p+02kQ!#6K$9vQ9xQ9yQ!#4Y19|Q9}Q9~Q:0Q:1Q!|y$Q!#I/]!#SHFh!$TaI!#W%[!#VLD9[Q9!%?V0!%|TWh!#Wl/O6!#K+Y!#J{/iQ9cQ!#T{$6Q!#To+!#;l%3!$Pj$!#U8&!#K?Lf0Q:4!{n7f=f<!{H-7!{HS!{=%!%}sG!#Az'!#Aq%J!#Aq69oO!%w,55f6!$g`%2!%w,G6O!%ex/!%w,+!s?$!~v'!tT$!%},Q!/:[%2S:5!#D@-7O2S:6!uM=!#CJ$7!tQ$f7O3S:7!u^7!sB$!u^N7!u^;7O!%}D:8Q1!%k+8!uG+!u>&!#FX\8O!#FX8Q:7!%}VE6i!vw/9!sp&!vt>!%rt$f9!%}X8!s?%!vqM9!vq;9O!%}XP:!y@&!uD/:!uDE:!t:$!/4H$!%}f4!s?%!%}c3!%}L;:!uD1!%}L+:O!%}L2<!y/;!uH+;!uH6;!#Qac<!yD;!v-%;!t|$f;!%}[J<!ts6<!w=E<!t:$f<!%}i8!s?%!%}f3!%}O;=!w=1!%}O+=O!%}O9!%}8;>!sq15!sq+>O!%}80@!x-D?!v96?!x-d@!x-A!#9_$f?!%}G5!%}0;A!uj1!%}0+A!uj,MQ!%|q;!%wF1!%|q+!s?$!vO+D!vODC!vO6C!vOdD!vOA!%ow$!'H\,!%|{;E!u^1!%|{+EO!%|{>F!s]1!%|{+!s?%!v;%H!v;DG!v;6G!v;dH!v;AG!tv$!'El4!%}5-H!uV1!%}5+!#e2$!$8I-K!uP8J!uP6J!uPdKO2S:8!uS?J!ts$fJO!%}J/!s7$S:9!%}G1K!t8=JO2S:!#9a&0S:;O2S:<Q2EQ:9!%6h%:;!%}N&!t,&=g03]1!s>$!s<'4!t>39Q2DQ13Q25fA!t>/IO2O2S:>!u52Q28Q:>!t40?Q6p!s=%!t3<:Q2;O1Q2C!sh$7Q:>!#BN%@!t,31_Q:@Q2!uT$Ag03^]!sH$!s8&B!t@%Cg03`HQ2;Q!sg,!$<]0KQ1MQ2BQ:CQ!/,-%:CQ6HQ:AQ!sk%!yH3!/`d2!s]'!/`?,Q2@Q!/`52S:DO1S:!%DK$!/`;%Q:C!%|S+:AQ:DO2S:F!tG&S:GQ59Q:D!tZ+!%<$;!sZ$!$:C%J!z{&@O2O3S:H!%}<3L!%}<9KQ1]Q:H!%}<%K!zT0p!|g$3S:IQ:Hp+03E!%}<;IO!%Ul,O2S:J!#RT%!$mJ9!%Wd%!t~$2S:K!%}B+27Q25fBQ::!sF&!xJ&L!wH3!#^6'WO!#b}%:M!wVCO!%~-1!%Wi/O2S:NO!%Ud<I!#TF,!%YZ%S:O!%=C1!tm5V!tm+P!tm01<Q1<!vc0!#Xd'!%gO$!v`BX!v`-!v]3CQ:8!v]/!vZ%f0!v2GX!v2+J!u[%!v/<J!v/-!sR+!$z5%f0!#g%/:M!#g%,:QO!#g%&JQ:QO3S:ReQ:R!#f~/!uU%!#f{1!-nh%!#fx3!&ut$!#{&A1[!#{&L1[O!$474!#foC\O!#eo7!s='O2O1S:S!$d'-:!$95D^!s{9^O!#fl?!#fi/O!vj63P!vj93Q!vjG3R!#~nMRO!#~n9p-0!~4'!s%@!%>z$!&#W~!&#W+!s8NE!sea!tL[!&%,@!s$C!&%MM7Gf;!&%C7!&%9$!sZ09Q8E!%AB$f1Q!&$h-!$9mMg03b=!sS57W!$7q77Wf=O6!#`}77W!#`k77W!$:w:!%{P%O6!$iMA\Q7d!%wv,YO1O2S:T!%6Y+!%>aH!#daE!s{+!srD!$;C9!&&{;7SQ7b!&&1F!&%\CQ!&$;[!$l=D8JQ!%~]_7aQ!%?%0g!%;9~!%;9$!s+$_!s+$!%:y/i2l4__p!%y`$l!#5QP1!#}x%f;!$&G'f6!#?%'}f6f!$Z1&5:O!%[_$j!/iJ&!#L}$1oQ8N!s9$8!/P}%6S!%8R%2dQ1K!%;P$!$>n&9!#>s$!ss$7l!%:z$7l!%:z=:!%:z2>!s9$?!#NM&f=Q!%:z&=Q1!%:z/!%:q78R!#@b&!tW$!%:_3!$n;$<O2f=!#?W/!#j<=!s+A!%:ff!%:`/!s+$l!%:f-R!%:f;T!%xO>!'DA$!#<0&!#u]3!'/0%d!s5,!#Bv%!#<^%O2!$+E%SO2fS!#@f%!sL$!%:A,!'F6%e!tu'!#Rl$TO!#mE&!'^\$!sD'!t-+!tB/U!s003RO1fOf!$+g$p!#m|&!sT$kp!'3f%31p+02Q!%:FN!#n8-Q2MQ!#K#-:K!yB%!#I4&:O!s6$S:UO2O2eS:V!sX7!%5F&2@!%98-B!%981!%xQ$!%6[,S:!%7L'!%6^&2@!%6^'2@!%6^,2@!%9;,BO1!tB0!%6b^!u_$!uT&!uQ?!%wO$:LQ2!v,$XO1S:Y!%9F-!s9%Z!%9F/:X!ui3!uf3:Y!uf+:Y!uf-:Y!uf':Z!tS,:Y!ub\1!ubE48!u#'!sO0!xaBA!u{%!x96A!x9,A!x9/A!x9<A!x9~!x97AO2S:[O1S:\!x90!s9$]!x91[!x9D\!x9,\!x9/\!x9+]!x9-\!x9~!x9$[!x94i2m1bn0112m01!'5,&212m!%{C%J!%>r$_!%|k1!+$?$!#Xl$!$:3+VQ:P!$9y-!#TJ&O2S:^Q!#Y9'S:_O1S:`!#T2?Q:!'VE%S!s0&!#T5':!#[t5Q:^O1!#WEL:`!u>,!wZ%!#T29!-#n%S!sR/!v7+O2O!%~T3:IO1S:aO1S:b!s9'HO1S:cO1S:d!uiBc!ui+c!ui,58!si$!u2+dQ:b!u'<Q:a!sj+a!sj1I!%B'1:IQ:H!%B''dQ:GO1S:eQ70Q!#^n'!%~K'KQ1:Q:e!%}&-!s9$!#e{'!#_l3!%}W0!sS+!'D1&2B!sJ=!sw$!#c=,:?!sO@9Q2DQ:=!sJ?!#f&&!sJ&pB012V!s+$W!%}'GY!sLHZ!sLH!%~EO!%~@6!}W$]!sL$j!}q1f0O!}u%j!}{&!v&%3!u|$!#k]+9m!$H$?9l!#km-2!#kmc3O!#n?8!$G}39kO1!&'X%n4H!$7H&ni2o3!s3'oi2p2r!,',$pQ95g03baQ94!%/%<yQ8{Q8|Q8}Q8~Q90!$XZd!$4q<!$4KB!$SB'3B!$SB-!#R-^!+ua%!$7il!$eT-!$jc\!,4C&9LO3S:f!tl'!sa@:fQ7dg03dD!sc$!$vr$QO2g03dgQ!+:$%!%e=2!$fcjf3Q2df0!'N6'dQ1K!$SG$!#Nz&3!#Nz,!#N:$5Q1@O3S:gQ2Mf8Q:g!#O/<Q:!/bi%:!'wI$!#Mh?!$]?@91Q9w!$5R-!%1u01CO1fDfrp!%1Y+!v7%!$YgN2!#8G'!~B+!%-tG2RQ6{Q9=Q!%1-'!%'^&O1!#SZ$!#hu+hO!%/$4:h!#:?$!%/$S!tG%6|f|Q98O2!tN,|!tN:!#5+b!tF3}Q9;!tF/}!tF<!#5bG!sI%Q97O5O3S:ieQ!s&&!#;#'!tu+!#<@$!%4N%!#;#-f!#8k9f!#8k-2m!v|28v!%?\<8t!#7G%!t-$d!t-:d!t-%i2q4BADc!s4$q!t<&i!t<2!%Tb1!/Je6!%Tb41!#ks,!&7`'!#kp'!#D0%O!&8a<Q7~!u>/E!u>:E!vF0!/Nv26I!$'S?2!+to@!$+8-!';w6rO!'#58O!'RiMf!vkE!&<I&q!vcU!vY$!'Rc46G!#=Z'r3_H!$M/$ri2s4RHO!s[%si2t3RB!s3%t!#ADB!#A>6!sF/i2u3_H!#a4$u!sSEv3_H!#}=$v!sSEw3_H!}d%w!sSEx3_H!uJ%x!sSEy3_H!s3%y!sSC!s+$^!sL?2!sy$z3PS!zw%!0];$^i2{3El!ta%{!w,Ci2|3E!&^J%|!sSE}3Eo!sS%}!sS?212X!|N&7!#4^0!'a[D7O!'g'R7!}%@!'aXO8O!'aXm5s!&K0'~3H!&JG%~i303Hn!s3$30!w8D313HP!sS%1!sSE23HR!sS%2!sSE32EQ!sR$3!zvD342r!s~%4!#Kf>!}n$0O1!,4v;Q!,4v&R!,4v'!,05$T!,4v4!sj;V!sj'W!sj+!,-t$Y!sj2Q!,''85[!sg'\!sg+!,&G$^!sg+!sY3_!sY'`!sY+!,%1$!,$}$!,$R'!,:B0!'H['!#ma%!+}:15d!s|'e!s|+!+|V$g!s|,4!s|44!s|12MQ!+{{%i!s\,5!s\45!s\-Q5jf0Q!+wx%l!s\,8!s\48!s\/2MQ!+wE%!+vr'!sT1!'B3'2Q!+sZ$o!sT,<!sT4!0YU,!sL+=!sL4!0YU&Q!+oH$!sL$?!sL4!-zJ&g03e!#W7$:!#4&%LQ5qQ5rQ!+kf$3g6!s>$p!+lE0fAp+021f5O7O9i353Hh!{T%!#:e$~!|ZC!}UI!}NI!}H2!sL?!}BHn21!sD'2!s/$!s'$i361opB213!,Ij%!#AB9!%_^$mi373Hpd!sW$7i383_H7!tQ$8i392C9!s2$9!#3MD:3_H!t?$3:!#;EGr!sLHu!sLHv!sLHw!sLHx!sLH!#=yj3;3HL!s3$3;i3<4HCk!sg$3<i3=4Hw!0wn$3=!yK=i3>3RNO!sM$>i3?3RNI!s3$?!z#Ci3@3RIN!sS$@!sSEA3RH!t5%Ai3B2RB!s2$B!s_C!yPEC3RPL!ss$C!sSED2R!sR%D!sREE2RP!sR$E!sREF3RNH!sS$F!sSEG2R!sR%G!sREH2R!w%%H!sR=i3I7HR_copy!xy$Ii3J3HW!w$%Ji3K3HWF!s3$K!wnEL3HM!sS%L!sSEM2HR!sR$M!u@EN2HC!sR$N!u@?O2HW!u;$Oi3P3HW!{C%PQ2_f6!#Cl5?!#:]&!/BXd!#E4Pf!#E1if!#E-n!#dv;2K!#NB%!vf'g03hdS:jQ24Q2KO2O3ei3Q2H!#C}$Qi3R1E!s1$!xM%Oi3S1r!s1$Si3T1c!s1$!$0=$0i3U2w!#3}$Ug03jKQ17Q!t%$O1O2eo").
Qed.
End HeaderArms.
