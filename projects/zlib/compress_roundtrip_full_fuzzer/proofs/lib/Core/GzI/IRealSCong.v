(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IRealSCong — IRealS.inflate_den (the binary's denied window) on SEQ twins and at any stream data_type
      (       ; pc-inflate       ,                ask; for P5's and A5's denied case; at ivar_ref)

    - [inflate_den_cong]: InflateIeqHarness.inflate_cong2's shape at inflate_den. Up to the leave it is that proof
      (W1M entry, ui_entry's pinv, I_loop); the leave is [den_leave_cong]: InflateIeqHarness.inf_leave_cong2's
      totals / check / data_type part at IRealS.lv_preI, then mode MEM.
    - [inflate_den_dt]: InflateDtOblivP.inflate_p_dt's shape at inflate_den. lv_preI does not read the call's
      data_type and overwrites it, so the leave agrees exactly. *)

From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.ModelRel
  ubsan_halts.ZlibSpec.zmodel.InflateInvW ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvKit
  Core.ZlibSpec.zmodel.InflateInvLoop Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall
  Core.ZlibSpec.zmodel.InflateIeq Core.ZlibSpec.zmodel.InflateIeqKit Core.ZlibSpec.zmodel.InflateIeqLoop
  Core.ZlibSpec.zmodel.InflateIeqApi ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateDtObliv
  Core.ZlibSpec.zmodel.InflateDtOblivP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** the denied leave, as inflate_den ends a SLeave *)
Definition den_leave (w : iw) : inflate_state * ZRet :=
  let '(s', c') := lv_preI w in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR).

Lemma inflate_den_W1M : forall iv st zc flush, inflateStateCheck st = false ->
  inflate_den iv st zc flush =
    let '(stop, w) := inf_loop iv flush (W1M st (icall_of_zcall zc)) in
    match stop with
    | SRet rc => (w_s w, zret_of_icall (w_c w) rc)
    | SLeave => den_leave w
    end.
Proof.
  intros iv st zc flush Hc. unfold inflate_den. rewrite Hc. unfold W1M, s_entryM, LOAD, wset_r. cbn.
  destruct (is_mode st =? TYPE); reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The data_type                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma lv_preI_sdt : forall d w, lv_preI (InflateDtObliv.sdt d w) = lv_preI w.
Proof.
  intros d [s [c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10] r]. unfold lv_preI. cbn.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Theorem inflate_den_dt : forall d s zc flush,
  InflateDtOblivP.zrdt (snd (inflate_den ivar_ref s (InflateDtOblivP.zcdt d zc) flush))
    = InflateDtOblivP.zrdt (snd (inflate_den ivar_ref s zc flush))
  /\ fst (inflate_den ivar_ref s (InflateDtOblivP.zcdt d zc) flush) = fst (inflate_den ivar_ref s zc flush).
Proof.
  intros d s zc flush. unfold inflate_den.
  change (icall_of_zcall (InflateDtOblivP.zcdt d zc)) with (InflateDtObliv.cdt d (icall_of_zcall zc)).
  destruct (inflateStateCheck s); [cbn [fst snd]; split; [apply InflateDtOblivP.zrdt_icall | reflexivity]|].
  set (s1 := if is_mode s =? TYPE then iset_mode s TYPEDO else s).
  set (c := icall_of_zcall zc).
  assert (E : (let w := LOAD (mkW s1 (InflateDtObliv.cdt d c) (mkIR 0 0 0 0 0 0 0 0 Z_OK)) in
               wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK))
              = InflateDtObliv.sdt d (let w := LOAD (mkW s1 c (mkIR 0 0 0 0 0 0 0 0 Z_OK)) in
                       wset_r w (irset_ret (irset_out (irset_in (w_r w) (ir_have (w_r w))) (ir_left (w_r w))) Z_OK))).
  { destruct c as [? ? ? ? ? ? ? ? ? ? ?]. reflexivity. }
  cbv zeta in E |- *. rewrite E. rewrite InflateDtOblivP.inf_loop_dt.
  destruct (inf_loop ivar_ref flush _) as [stop w2]. cbn [fst snd].
  destruct stop as [|rc].
  - rewrite lv_preI_sdt. destruct (lv_preI w2). split; reflexivity.
  - cbn [fst snd InflateDtObliv.sdt w_s w_c]. split; [apply InflateDtOblivP.zrdt_icall | reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* SEQ twins                                                                  *)
(* ------------------------------------------------------------------------- *)

Section LeaveDen.
  Ltac lvred := cbn [RESTORE w_s w_c w_r cdt
       icset_next_out icset_avail_out icset_next_in icset_avail_in icset_total_in icset_total_out icset_adler icset_data_type
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       iset_hold iset_bits iset_total iset_check iset_mode
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  Ltac zret_tac := unfold zret_dteq, zret_of_icall, zstrm_of_icall;
                   cbn [zr_rc zr_consumed zr_output zr_strm zs_total_in zs_total_out zs_adler zs_msg
                        ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg];
                   repeat split; reflexivity.

  Lemma den_leave_cong : forall s1 s2 c d r,
    SEQX (chk_guard s1 r) s1 s2 ->
    RZS (den_leave (mkW s1 c r)) (den_leave (mkW s2 (cdt c d) r)).
  Proof.
    intros s1 s2 c d r SQ. dstate1 s1. dstate2 s2. dcall c. dregs r. pose proof SQ as SQ0. seq_open_keep SQ.
    unfold den_leave, lv_preI. lvred.
    set (G := chk_guard _ _) in SQ0.
    destruct (negb (Z.land f_wrap 4 =? 0) && negb (wrap32 (r_out - r_left) =? 0)) eqn:UPD; cbn iota beta.
    - assert (HG : G = true).
      { subst G. apply andb_prop in UPD. destruct UPD as [U1 U2]. unfold chk_guard. cbn [is_wrap ir_out ir_left].
        apply Bool.orb_true_intro. right. apply andb_true_intro. split.
        - destruct (Z.eqb_spec f_wrap 0) as [E|E]; [| reflexivity]. exfalso. rewrite E in U1. discriminate U1.
        - destruct (Z.eqb_spec r_out r_left) as [E|E]; [| reflexivity]. exfalso. rewrite E, Z.sub_diag in U2. discriminate U2. }
      rewrite (CK HG).
      match goal with |- context [UPDATE_CHECK_bytes ?B f_check] =>
        lazymatch B with context [g_window] =>
          match goal with |- context [UPDATE_CHECK_bytes ?A f_check] =>
            lazymatch A with context [f_window] => rewrite (UPDATE_CHECK_flags A B eq_refl) end end end end.
      wred0. split; [zret_tac|]. cbn [fst]. unfold SEQ. subst G. weq_auto.
    - wred0. split; [zret_tac|]. cbn [fst]. unfold SEQ. subst G. weq_auto.
      (* SEQ respec at MEM, as inf_leave_cong2's MEM branch: a live check at MEM was live at the entry *)
      intros X. apply CK. unfold chk_guard. apply Bool.orb_true_intro. left.
      apply live_check_quiet_fw in X; [destruct X as [F W]| right; right; left; reflexivity].
      apply live_check_fw; assumption.
  Qed.
End LeaveDen.

Theorem inflate_den_cong : forall s1 s2 zc d flush,
  UI s1 -> zcall_ok zc -> WCL s1 -> SEQ s1 s2 ->
  RZS (inflate_den ivar_ref s1 zc flush) (inflate_den ivar_ref s2 (zc_dt zc d) flush).
Proof.
  intros s1 s2 zc d flush U ZC WC SQ.
  assert (EC : inflateStateCheck s2 = inflateStateCheck s1) by (unfold inflateStateCheck; rewrite (SEQ_mode s1 s2 SQ); reflexivity).
  destruct (inflateStateCheck s1) eqn:Hc.
  - unfold inflate_den. rewrite Hc, EC. split; [| exact SQ].
    unfold zret_dteq, zret_of_icall, zstrm_of_icall, icall_of_zcall, zc_dt, zs_with_dt. destruct zc as [inp ao z]. cbn.
    repeat split; reflexivity.
  - rewrite (inflate_den_W1M ivar_ref s1 zc flush Hc), (inflate_den_W1M ivar_ref s2 (zc_dt zc d) flush EC).
    set (w1 := W1M s1 (icall_of_zcall zc)).
    assert (EW : W1M s2 (icall_of_zcall (zc_dt zc d)) = mkW (s_entryM s2) (cdt (w_c w1) d) (w_r w1)).
    { subst w1. unfold W1M, cdt. destruct zc as [inp ao z]. cbn.
      pose proof (s_entryM_fields s1) as (E1 & E2 & _). pose proof (s_entryM_fields s2) as (F1 & F2 & _).
      rewrite E1, E2, F1, F2. destruct SQ as [C _]. unfold icoreq in C.
      replace (is_hold s2) with (is_hold s1) by congruence. replace (is_bits s2) with (is_bits s1) by congruence. reflexivity. }
    rewrite EW.
    pose proof (ui_entry s1 zc U ZC WC) as PI. fold w1 in PI.
    assert (WQ : WEQ w1 (mkW (s_entryM s2) (cdt (w_c w1) d) (w_r w1))).
    { subst w1. unfold W1M. cbn [w_c w_r]. apply WEQ_SEQ; [apply SEQ_entryM; exact SQ | reflexivity]. }
    pose proof (I_loop ivar_ref flush _ _ _ _ (zcall_NI zc ZC) (zcall_NO zc ZC) eq_refl _ _ PI WQ) as [EF WQ'].
    destruct (inf_loop ivar_ref flush w1) as [stop wa].
    destruct (inf_loop ivar_ref flush (mkW (s_entryM s2) (cdt (w_c w1) d) (w_r w1))) as [stop' wb].
    cbn [fst snd] in EF, WQ'. subst stop'.
    destruct wa as [sa ca ra], wb as [sb cb rb]. destruct WQ' as (Ec & Er & SQ'). cbn [w_c w_r w_s] in Ec, Er, SQ'.
    subst rb. rewrite Ec.
    destruct stop as [|rc].
    + apply den_leave_cong. exact SQ'.
    + split.
      * unfold zret_dteq, zret_of_icall, zstrm_of_icall, cdt. destruct ca. cbn. repeat split; reflexivity.
      * cbn [fst w_s]. unfold SEQ. eapply SEQX_mono; [| exact SQ']. unfold chk_guard. intros ->. reflexivity.
Qed.
