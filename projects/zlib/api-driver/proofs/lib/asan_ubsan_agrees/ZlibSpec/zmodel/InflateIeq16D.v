(*         (Part D, the inflate DU lift's W case,           ;                               ): SEQ_INFL16D, the SEQ
   congruence of the DENIED window grant. HarnessFacts.inflate_p's MEM branch skips the leave's total / adler /
   data_type updates that the hooked model and J6U's ICallN6 make, so SEQ_INFL16G does not reach that result; this file
   compares the hooked model's denied result, over InflateHmBridge.lv_pre, for two SEQ-related CAR runs that leave.
   - loop_core: inflate_p_seq2's loop part on its own: from the head-erased CAR state the two loops stop alike and end in
     the same call record and registers with SEQX states (the padded runs, InflateIeqLoopC.I_loopc, back by
     InflatePad.inf_loop_pad and InflateIeqFrame.inf_loop_cfr);
   - lv_pre_cong: lv_pre's updates on two SEQX states with the same call and registers keep zret_dteq, SEQ of the MEM
     states (a check live at MEM was live at the exit: InflateIeq.live_check_quiet_fw / live_check_fw) and data_type;
   - the head comes back by InflatePHead.inf_loop_entry_head. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate InflateGarbBase InflateGarb
  InflateInvW InflateInv InflateInvKit InflateInvC InflateInvCall InflateInvApi
  InflateIeq InflateIeqKit InflateIeqApi HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef InflatePHead InflatePad InfcCall InflateHmBridge
  InflateIeqFrame InflateIeqLoopC InflateIeq16.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(** ** the two loops from the head-erased CAR states *)
Theorem loop_core : forall iv, iv_aux iv = true -> forall t1 t2 zc fl,
  UIc t1 -> WCL t1 -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> SEQ t1 t2 ->
  let c0 := icall_of_zcall zc in
  (*                        , zlib 1.4: rt14's InflatePad.inf_loop_pad holds off the need-dictionary return (1.4's
     DICT arm moves total_in); the one citer, seq16_denied, has two leaves *)
  fst (inf_loop iv fl (W1M t1 c0)) <> SRet Z_NEED_DICT ->
  let a := snd (inf_loop iv fl (W1M t1 c0)) in let b := snd (inf_loop iv fl (W1M t2 c0)) in
  fst (inf_loop iv fl (W1M t2 c0)) = fst (inf_loop iv fl (W1M t1 c0))
  /\ w_c b = w_c a /\ w_r b = w_r a /\ SEQX (chk_guard (w_s a) (w_r a)) (w_s a) (w_s b).
Proof.
  intros iv AUX t1 t2 zc fl UT WT ZC N4 SQ c0 ND. cbv zeta.
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc t1 zc UT ZC N4 WT) as PI. fold c0 in PI.
  assert (WQ : WEQ (wpad (W1M t1 c0)) (wpad (W1M t2 c0))).
  { rewrite !InflatePad.wpad_eq. unfold W1M. cbn [w_s w_c w_r].
    pose proof (s_entryM_fields t1) as (E1 & E2 & _). pose proof (s_entryM_fields t2) as (F1 & F2 & _).
    rewrite E1, E2, F1, F2.
    replace (is_hold t2) with (is_hold t1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    replace (is_bits t2) with (is_bits t1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    rewrite <- (InflateIeq16.cdt_self (InflatePad.padc c0)) at 2.
    apply WEQ_SEQ; [apply SEQ_entryM; exact SQ | reflexivity]. }
  pose proof (InflateIeqLoopC.I_loopc iv fl _ _ _ _ HNI4 HNO AUX _ _ PI WQ) as [EF WQ'].
  assert (ND2 : fst (inf_loop iv fl (W1M t2 c0)) <> SRet Z_NEED_DICT).
  { rewrite <- (InflatePad.inf_loop_pad_fst iv fl (W1M t2 c0)). first [rewrite <- EF | rewrite EF].
    rewrite (InflatePad.inf_loop_pad_fst iv fl (W1M t1 c0)). exact ND. }
  rewrite (InflatePad.inf_loop_pad iv fl (W1M t1 c0) ND) in EF, WQ'.
  rewrite (InflatePad.inf_loop_pad iv fl (W1M t2 c0) ND2) in EF, WQ'. cbn [fst snd] in EF, WQ'.
  pose proof (InflateIeqFrame.inf_loop_cfr iv fl (W1M t1 c0)) as D1. pose proof (InflateIeqFrame.inf_loop_cfr iv fl (W1M t2 c0)) as D2.
  destruct (inf_loop iv fl (W1M t1 c0)) as [stop [sa ca ra]]. destruct (inf_loop iv fl (W1M t2 c0)) as [stop' [sb cb rb]].
  cbn [fst snd w_c] in EF, D1, D2 |- *. cbn [W1M w_c] in D1, D2.
  rewrite !InflatePad.wpad_eq in WQ'. destruct WQ' as (Ec & Er & SQ'). cbn [fst snd w_s w_c w_r] in Ec, Er, SQ'.
  apply InflateIeq16.padr_inj in Er.
  assert (Ecb : cb = ca) by (apply InflateIeq16.padc_eq; [exact Ec | congruence]).
  replace (chk_guard sa (InflatePad.padr ra)) with (chk_guard sa ra) in SQ' by (destruct ra; reflexivity).
  split; [symmetry; exact EF|]. split; [exact Ecb|]. split; [exact Er | exact SQ'].
Qed.

(** ** the denied grant's result: lv_pre's updates, then mode MEM *)
Ltac lvred := cbn [RESTORE w_s w_c w_r
     icset_next_out icset_avail_out icset_next_in icset_avail_in icset_total_in icset_total_out icset_adler icset_data_type
     ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
     iset_hold iset_bits iset_total iset_check iset_mode
     is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
     is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
     is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits
     ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
Ltac zret_tac := unfold zret_dteq, zret_of_icall, zstrm_of_icall;
                 cbn [zr_rc zr_consumed zr_output zr_strm zs_total_in zs_total_out zs_adler zs_msg
                      ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg];
                 repeat split; reflexivity.

Lemma lv_pre_cong : forall s1 s2 c r, SEQX (chk_guard s1 r) s1 s2 ->
  zret_dteq (zret_of_icall (snd (InflateHmBridge.lv_pre (mkW s1 c r))) Z_MEM_ERROR)
            (zret_of_icall (snd (InflateHmBridge.lv_pre (mkW s2 c r))) Z_MEM_ERROR)
  /\ SEQ (iset_mode (fst (InflateHmBridge.lv_pre (mkW s1 c r))) MEM) (iset_mode (fst (InflateHmBridge.lv_pre (mkW s2 c r))) MEM)
  /\ ic_data_type (snd (InflateHmBridge.lv_pre (mkW s2 c r))) = ic_data_type (snd (InflateHmBridge.lv_pre (mkW s1 c r))).
Proof.
  intros s1 s2 c r SQ. dstate1 s1. dstate2 s2. dcall c. dregs r. pose proof SQ as SQ0. seq_open_keep SQ.
  set (G := chk_guard _ _) in SQ0.
  unfold InflateHmBridge.lv_pre. lvred.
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
    wred0. split; [zret_tac|]. split; [| reflexivity]. unfold SEQ. subst G. weq_auto.
  - wred0. split; [zret_tac|]. split; [| reflexivity]. unfold SEQ. subst G. weq_auto.
    (* a check live at MEM means wrap <> 0 and flags <> -1, so it was live at the exit *)
    intros X. apply CK. unfold chk_guard. apply Bool.orb_true_intro. left.
    apply live_check_quiet_fw in X; [destruct X as [F W]| right; right; left; reflexivity].
    apply live_check_fw; assumption.
Qed.

Lemma SEQX_sethead : forall a1 a2 r h, SEQX (chk_guard a1 r) a1 a2 ->
  SEQX (chk_guard (iset_head a1 h) r) (iset_head a1 h) (iset_head a2 h).
Proof.
  intros a1 a2 r h (C & R). split; [| exact R].
  unfold icoreq in *. destruct a1, a2. cbn in *. injection C. intros. congruence.
Qed.

(** ** SEQ_INFL16D, at any variant with the auxiliary fields *)
Theorem seq16_denied : forall iv, iv_aux iv = true -> forall s1 s2 zc fl w1 w2,
  InflateCarDef.CAR s1 -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> SEQ s1 s2 ->
  inf_loop iv fl (InflateHmBridge.went s1 zc) = (SLeave, w1) -> inf_loop iv fl (InflateHmBridge.went s2 zc) = (SLeave, w2) ->
  RZS (iset_mode (fst (InflateHmBridge.lv_pre w1)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre w1)) Z_MEM_ERROR)
      (iset_mode (fst (InflateHmBridge.lv_pre w2)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre w2)) Z_MEM_ERROR)
  /\ zs_data_type (zstrm_of_icall (snd (InflateHmBridge.lv_pre w2))) = zs_data_type (zstrm_of_icall (snd (InflateHmBridge.lv_pre w1))).
Proof.
  intros iv AUX s1 s2 zc fl w1 w2 (U & WC & _ & _) ZC N4 SQ0 L1 L2.
  set (t1 := iset_head s1 0) in *. set (t2 := iset_head s2 0) in *.
  assert (UT : UIc t1) by exact U. assert (WT : WCL t1) by exact WC.
  assert (SQ : SEQ t1 t2) by (apply InflateIeq16.SEQ_sethead; exact SQ0).
  assert (EH : is_head s2 = is_head s1) by (destruct SQ0 as [C _]; unfold icoreq in C; congruence).
  set (c0 := icall_of_zcall zc) in *.
  (* the runs from s1 / s2 are the head-erased runs with the head put back *)
  assert (R1 : inf_loop iv fl (InflateHmBridge.went s1 zc)
               = (fst (inf_loop iv fl (W1M t1 c0)), InflatePHead.whd (snd (inf_loop iv fl (W1M t1 c0))) (is_head s1))).
  { change (InflateHmBridge.went s1 zc) with (InflatePHead.wentry (InflatePHead.sent s1) c0).
    rewrite <- (InflateIeq16.iset_head_eta s1) at 1. rewrite <- (InflateIeq16.iset_head_head s1 0 (is_head s1)).
    rewrite InflatePHead.inf_loop_entry_head. reflexivity. }
  assert (R2 : inf_loop iv fl (InflateHmBridge.went s2 zc)
               = (fst (inf_loop iv fl (W1M t2 c0)), InflatePHead.whd (snd (inf_loop iv fl (W1M t2 c0))) (is_head s2))).
  { change (InflateHmBridge.went s2 zc) with (InflatePHead.wentry (InflatePHead.sent s2) c0).
    rewrite <- (InflateIeq16.iset_head_eta s2) at 1. rewrite <- (InflateIeq16.iset_head_head s2 0 (is_head s2)).
    rewrite InflatePHead.inf_loop_entry_head. reflexivity. }
  rewrite R1 in L1. rewrite R2 in L2. rewrite EH in L2. clear R1 R2.
  assert (ND : fst (inf_loop iv fl (W1M t1 c0)) <> SRet Z_NEED_DICT).
  { injection L1 as E1 _. rewrite E1. discriminate. }
  pose proof (loop_core iv AUX t1 t2 zc fl UT WT ZC N4 SQ) as K. fold c0 in K. cbv zeta in K. specialize (K ND).
  destruct (inf_loop iv fl (W1M t1 c0)) as [st1 [sa ca ra]]. destruct (inf_loop iv fl (W1M t2 c0)) as [st2 [sb cb rb]].
  cbn [fst snd w_s w_c w_r] in K. destruct K as (_ & -> & -> & SQ').
  injection L1 as _ <-. injection L2 as _ <-.
  unfold InflatePHead.whd. cbn [w_s w_c w_r].
  destruct (lv_pre_cong _ _ ca ra (SEQX_sethead _ _ _ (is_head s1) SQ')) as (Z & S & D).
  split; [split; [exact Z | exact S] | exact D].
Qed.

(** **        's text (      ): the driver's model (ivar_16) *)
Theorem SEQ_INFL16D : forall s1 s2 zc fl w1 w2,
  InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateIeq.SEQ s1 s2 ->
  inf_loop ivar_16 fl (InflateHmBridge.went s1 zc) = (SLeave, w1) -> inf_loop ivar_16 fl (InflateHmBridge.went s2 zc) = (SLeave, w2) ->
  InflateIeqApi.RZS (iset_mode (fst (InflateHmBridge.lv_pre w1)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre w1)) Z_MEM_ERROR)
                    (iset_mode (fst (InflateHmBridge.lv_pre w2)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre w2)) Z_MEM_ERROR)
  /\ zs_data_type (zstrm_of_icall (snd (InflateHmBridge.lv_pre w2))) = zs_data_type (zstrm_of_icall (snd (InflateHmBridge.lv_pre w1))).
Proof. exact (seq16_denied ivar_16 eq_refl). Qed.
(* LIA_LEAK firewall: the kits loaded above set zify's division flag to false; every loader of this file gets back the
   default *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
