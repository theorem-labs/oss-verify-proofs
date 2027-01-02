(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(* pc-inflate            (the carrier's ARM 20): CAR through one inflate call, the dsl's inflate_hm under any hooks.
   InflateHmBridge relates inflate_hm to the plain inflate_p (up to is_length in dead modes), or gives the denied window
   grant (mode MEM, after the leave's total / check update). The plain side keeps the carrier: InfcCall.postc (UIc),
   InfcWb0.postw (WCL), both on the head-erased state, and InflateWbFrame (wbits <= 15, wrap kept, at iv_16). *)
From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.InflateInvW
  Core.ZlibSpec.zmodel.InflateInvC Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateLeave
  Core.ZlibSpec.zmodel.InflateCarDef Core.ZlibSpec.zmodel.InflateCarrier Core.ZlibSpec.zmodel.InflateWbFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflatePHead
  Core.ZlibSpec.zmodel.InflateIeq Core.ZlibSpec.zmodel.InflateHead Core.ZlibSpec.zmodel.InflateHmBridge
  Core.ZlibSpec.zmodel.InfcCall Core.ZlibSpec.zmodel.InfcWb0 Core.ZlibSpec.zmodel.InfcLoop
  Core.ZlibSpec.zmodel.InflatePad ubsan_halts.ZlibSpec.zmodel.FillWinModel Core.ZlibSpec.zmodel.InflateCall
  Core.ZlibSpec.zmodel.InflateLxsFrame Core.ZlibSpec.zmodel.InflateBkOk.
(* the proofs below were written with zify's division flag false (the value under InflateCarrier before its
   firewall); Local, so no loader sees it *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Open Scope Z_scope.

(** a dead mode's length is free in u32 *)
Lemma SRNGq_length_q : forall s v, SRNGq s -> 0 <= v < 2 ^ 32 -> SRNGq (iset_length s v). Proof. srng_set. Qed.

Lemma car_set_length : forall p l, CAR p -> InflateIeq.live_length p = false -> 0 <= l < 2 ^ 32 -> CAR (iset_length p l).
Proof.
  intros p l ((R & SI & B39 & _) & W & Wb & L & LX) HL Hl. destruct R as (SR & (B & H) & WS).
  apply car_of; cbs.
  - change (iset_head (iset_length p l) 0) with (iset_length (iset_head p 0) l). apply SRNGq_length_q; [exact SR| exact Hl].
  - exact B.
  - exact H.
  - exact WS.
  - destruct SI as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13).
    unfold InflateIeq.live_length in HL. cbv zeta in HL.
    refine (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj _ (conj _ (conj _ (conj _ (conj _ (conj S12 S13))))))))))));
      cbs; intros HM; exfalso; first [rewrite HM in HL | destruct HM as [HM|HM]; rewrite HM in HL]; cbv in HL; discriminate HL.
  - exact B39.
  - exact W.
  - exact Wb.
  - exact L.
  - exact LX.
Qed.

Lemma iset_length_eta : forall s, iset_length s (is_length s) = s. Proof. intros []. reflexivity. Qed.

(** the header side against the plain side: equal up to is_length, which is free only in a dead mode *)
Lemma car_brel : forall hs ps, CAR ps -> iset_length hs 0 = iset_length ps 0 ->
  (InflateIeq.live_length ps = true -> is_length hs = is_length ps) ->
  (is_length hs = is_length ps \/ 0 <= is_length hs < 2 ^ 32) -> CAR hs.
Proof.
  intros hs ps C B1 B2 B3.
  assert (Eh : hs = iset_length ps (is_length hs)).
  { rewrite <- (iset_length_eta hs) at 1. change (iset_length hs (is_length hs)) with (iset_length (iset_length hs 0) (is_length hs)).
    rewrite B1. reflexivity. }
  destruct (InflateIeq.live_length ps) eqn:HL.
  - rewrite Eh, (B2 eq_refl), iset_length_eta. exact C.
  - destruct B3 as [B3|B3].
    + rewrite Eh, B3, iset_length_eta. exact C.
    + rewrite Eh. exact (car_set_length ps _ C HL B3).
Qed.

(** ** CAR v4's LXSw is InflateLxsFrame.LXN (the state-only part) plus the back clause BKm (InflateBkOk's walk) *)
Lemma lxsw_split : forall s, LXSw s <-> InflateLxsFrame.LXN s /\ BKm s.
Proof.
  intros s. unfold LXSw, InflateLxsFrame.LXN, BKm. split.
  - intros (A & B & C & D & E & F). exact (conj (conj A (conj B (conj C (conj D F)))) E).
  - intros ((A & B & C & D & F) & E). exact (conj A (conj B (conj C (conj D (conj E F))))).
Qed.

(** the leave's tail, window update and register write-back keep wrap, wbits, flags, havedict and the mode *)
Lemma f5_tail : forall flush s c r, InflateLxsFrame.F5 s (fst (leave_tail flush s c r)).
Proof.
  intros flush s c r. rewrite InflateCall.leave_tail_fstW. cbv zeta.
  destruct (_ && _); destruct s; repeat split; reflexivity.
Qed.
Lemma f5_core : forall s src e c, InflateLxsFrame.F5 s (uw_core s src e c).
Proof. intros s src e c. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & ->). destruct s; repeat split; reflexivity. Qed.
Lemma f5_fresh : forall s b g, InflateLxsFrame.F5 s (uw_fresh s b g). Proof. intros [] b g; repeat split; reflexivity. Qed.
Lemma f5_hb : forall s h b, InflateLxsFrame.F5 s (iset_bits (iset_hold s h) b). Proof. intros [] h b; repeat split; reflexivity. Qed.

(** the leave keeps LXN. Its MEM exit (no window granted) is reached only when the window update was needed with no
    window, so wsize 0: then output was produced, so the loop left past DICT (WCLX) and before BAD, where LXN carries
    to any mode *)
Lemma leave_lxn : forall ans flush s c r,
  (is_wsize s = 0 \/ is_wsize s = arr_len (is_window s)) -> (arr_len (is_window s) = 0 <-> is_window_blk s = None) ->
  WCLX (mkW s c r) -> InflateLxsFrame.LXN s -> InflateLxsFrame.LXN (fst (fst (inf_leave_p ans flush (mkW s c r)))).
Proof.
  intros ans flush s c r Hws WIff [_ D] L. cbn [w_s w_r] in D.
  unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r].
  pose proof (InflateCall.hb_keep s (ir_hold r) (ir_bits r)) as (_ & _ & Hm & Hk & Hs). cbv zeta in Hm, Hk, Hs.
  pose proof (cRest_facts c r) as (_ & _ & _ & Kao & _).
  pose proof (InflateLxsFrame.lxn_f5 _ _ (f5_hb s (ir_hold r) (ir_bits r)) L) as LR.
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) in *. clearbody sR.
  destruct (leave_need flush sR (cRest c r) r) eqn:LN; [destruct (is_window_blk sR) eqn:WB; [| destruct ans as [[b g]|]] |];
    cbn [fst].
  - apply (InflateLxsFrame.lxn_f5 sR); [| exact LR]. eapply InflateLxsFrame.f5_trans; [apply f5_core| apply f5_tail].
  - apply (InflateLxsFrame.lxn_f5 sR); [| exact LR].
    eapply InflateLxsFrame.f5_trans; [apply f5_fresh| eapply InflateLxsFrame.f5_trans; [apply f5_core| apply f5_tail]].
  - assert (Hz : is_wsize sR = 0).
    { rewrite Hs. destruct Hws as [X|X]; [exact X| rewrite X; apply WIff; symmetry; exact Hk]. }
    unfold leave_need in LN. rewrite Kao, Hz in LN. cbn [Z.eqb negb orb] in LN.
    apply andb_prop in LN as [LN _]. apply andb_prop in LN as [LO LB].
    apply negb_true_iff in LO. apply Z.eqb_neq in LO. apply Z.ltb_lt in LB. rewrite Hm in LB.
    destruct (Z.le_gt_cases (is_mode s) DICT) as [X|X]; [exfalso; exact (LO (D X))|].
    apply InflateLxsFrame.lxn_mode; [exact LR| rewrite Hm; unfold HEAD, DICT, BAD, SYNC in *; lia ..|].
    unfold MEM, FLAGS. lia.
  - apply (InflateLxsFrame.lxn_f5 sR); [apply f5_tail| exact LR].
Qed.

(** the plain call keeps the carrier *)
Section Plain.
  Variable iv : ivariant.
  (* CAR v4: InflateBkOk.inflate_p_bk needs iv_aux (LEN resets back by an aux step); one boolean, so the callers'
     eq_refl at ivar_16 still checks *)
  Hypothesis H16A : iv_16 iv && iv_aux iv = true.

  (** LXN through the call: the entry's TYPE -> TYPEDO, the loop (InflateLxsFrame), the leave above *)
  Lemma inflate_p_lxn : forall ans s zc flush, UIc s -> WCL s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    InflateLxsFrame.LXN s -> InflateLxsFrame.LXN (fst (fst (inflate_p iv ans s zc flush))).
  Proof.
    intros ans s zc flush U W ZC N4 L.
    destruct (inflateStateCheck s) eqn:Hc.
    - unfold inflate_p. rewrite Hc. cbn [fst]. exact L.
    - rewrite (InflateCall.inflate_p_W1M iv ans s zc flush Hc).
      pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
      assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
      pose proof (InfcCall.entryc s zc U ZC N4 W) as PI.
      pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
      pose proof (InfcLoop.inf_loop_exit_wcl iv flush _ _ _ _ HNI4 HNO _ PI) as XW.
      assert (L0 : InflateLxsFrame.LXN (w_s (W1M s (icall_of_zcall zc)))).
      { unfold W1M, s_entryM. cbn [w_s]. exact (InflateLxsFrame.lxn_sent s L). }
      pose proof (InflateLxsFrame.inf_loop_lxn iv flush _ (proj1 (andb_prop _ _ H16A)) L0) as XL.
      (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in); the leave reads it exactly *)
      destruct (InflatePad.inf_loop_pad_ex iv flush (W1M s (icall_of_zcall zc))) as (tq & EQ0 & Etq).
      rewrite EQ0 in X, XW. cbv zeta in X, XW. cbn [fst snd] in X, XW.
      destruct (inf_loop iv flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. cbn [fst snd] in X, XW, XL, Etq |- *.
      rewrite InflatePad.tin_set_eq in X, XW. cbn [w_c] in Etq.
      destruct stop as [|rc].
      + rewrite (Etq ltac:(discriminate)), InflatePad.icset_total_in_id in X, XW.
        rewrite InflatePad.wpad_eq in X, XW. cbn [w_s w_c w_r] in X, XW, XL.
        destruct X as (LR & _).
        rewrite <- (InfcCall.leave_state_pad ans flush (mkW s' c' r')). rewrite InflatePad.wpad_eq. cbn [w_s w_c w_r].
        apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _). unfold WINV in WI. destruct WI as (WL & _ & WNiff & Wsz).
        apply leave_lxn; [rewrite WL; exact Wsz | rewrite WL; exact WNiff | exact XW| exact XL].
      + cbn [fst w_s]. exact XL.
  Qed.

  Theorem car_p : forall ans s zc flush, CAR s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    CAR (fst (fst (inflate_p iv ans s zc flush))).
  Proof using iv H16A.
    intros ans s zc flush C ZC N4. pose proof C as (U & WC & Wb & L & X).
    assert (WC0 : WCL (iset_head s 0)) by exact WC.
    pose proof (InfcCall.postc iv ans (iset_head s 0) zc flush U ZC N4 WC0) as PU.
    pose proof (InfcWb0.postw iv ans (iset_head s 0) zc flush U WC0 ZC N4) as PW.
    pose proof (inflate_p_lxn ans (iset_head s 0) zc flush U WC0 ZC N4 (proj1 (proj1 (lxsw_split s) X))) as PX.
    pose proof (InflateBkOk.inflate_p_bk iv ans s zc flush (proj1 (andb_prop _ _ H16A)) (proj2 (andb_prop _ _ H16A))
                  C (proj2 (proj1 (lxsw_split s) X)) ZC N4) as PK.
    pose proof (inflate_p_wb iv (proj1 (andb_prop _ _ H16A)) ans s zc flush Wb) as (PB & PR).
    rewrite InflatePHead.inflate_p_head in PU, PW, PX.
    destruct (inflate_p iv ans s zc flush) as [[s' z] a]. cbn [fst] in PU, PW, PX, PK, PB, PR |- *.
    refine (conj PU (conj PW (conj PB (conj _ (proj2 (lxsw_split s') (conj PX PK)))))).
    unfold WLOW in *. rewrite PR. exact L.
  Qed.
End Plain.


(** ** the denied window grant: mode MEM after the leave's total / check update *)
Lemma SRNGq_total_q : forall s v, SRNGq s -> 0 <= v < 2 ^ 64 -> SRNGq (iset_total s v). Proof. srng_set. Qed.
Lemma SRNGq_check_q : forall s v, SRNGq s -> 0 <= v < 2 ^ 64 -> SRNGq (iset_check s v). Proof. srng_set. Qed.

Lemma car_mem_tc : forall S tt v, CAR (iset_mode S MEM) -> 0 <= tt < 2 ^ 64 -> 0 <= v < 2 ^ 64 ->
  CAR (iset_mode (iset_check (iset_total S tt) v) MEM).
Proof.
  intros S tt v ((R & SI & B39 & _) & W & Wb & L & LX) Ht Hv. destruct R as (SR & (B & H) & WS).
  pose proof SI as (W1 & W2 & _).
  apply car_of; cbs.
  - change (iset_head (iset_mode (iset_check (iset_total S tt) v) MEM) 0)
      with (iset_check (iset_total (iset_mode (iset_head S 0) MEM) tt) v).
    apply SRNGq_check_q; [apply SRNGq_total_q; [exact SR| exact Ht]| exact Hv].
  - exact B.
  - exact H.
  - exact WS.
  - apply (sinv_core (iset_head (iset_mode S MEM) 0)); [reflexivity| exact W1| exact W2| exact SI].
  - exact B39.
  - exact W.
  - exact Wb.
  - exact L.
  - exact LX.
Qed.

Section Denied.
  Variable iv : ivariant.
  Hypothesis H16 : iv_16 iv = true.

  Lemma inflate_p_leave : forall ans s zc flush wp, inflateStateCheck s = false ->
    inf_loop iv flush (InflateHmBridge.went s zc) = (SLeave, wp) ->
    fst (inflate_p iv ans s zc flush) = fst (inf_leave_p ans flush wp).
  Proof.
    intros ans s zc flush wp Hc EL. rewrite (InflatePHead.inflate_p_entry iv ans s zc flush Hc).
    change (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)) with (InflateHmBridge.went s zc).
    rewrite EL. reflexivity.
  Qed.

  (** the loop's exit: its out buffer holds bytes and out / left / put are in range (InfcLoop's exit invariant) *)
  Lemma exit_outb : forall flush s zc, UIc (iset_head s 0) -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    WCL s ->
    let w := snd (inf_loop iv flush (InflateHmBridge.went s zc)) in
    let c := w_c w in let r := w_r w in
    (forall i, 0 <= i < ir_put r + ir_left r -> 0 <= arr_get (ic_outbuf c) i < 256)
    /\ 0 <= ir_put r /\ 0 <= ir_left r <= ir_out r /\ ir_out r - ir_left r <= ir_put r /\ ir_put r + ir_left r < 2 ^ 32.
  Proof.
    intros flush s zc U ZC N4 WC. cbv zeta.
    enough (G : let w := snd (inf_loop iv flush (InflateHmBridge.went (iset_head s 0) zc)) in
                let c := w_c w in let r := w_r w in
                (forall i, 0 <= i < ir_put r + ir_left r -> 0 <= arr_get (ic_outbuf c) i < 256)
                /\ 0 <= ir_put r /\ 0 <= ir_left r <= ir_out r /\ ir_out r - ir_left r <= ir_put r /\ ir_put r + ir_left r < 2 ^ 32).
    { change (InflateHmBridge.went (iset_head s 0) zc)
        with (InflatePHead.wentry (InflatePHead.sent (iset_head s 0)) (icall_of_zcall zc)) in G.
      rewrite InflatePHead.inf_loop_entry_head in G. cbn [snd] in G. exact G. }
    pose proof (InflateInvCall.zcall_NI zc ZC) as HNI. pose proof (InflateInvCall.zcall_NO zc ZC) as HNO.
    assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
    pose proof (InfcCall.entryc (iset_head s 0) zc U ZC N4 WC) as PI.
    pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
    (* [14]                            InflatePad.inf_loop_pad_ex; only the out buffer and registers are read *)
    match type of X with context [inf_loop iv flush (InflateInvC.wpad ?w0)] =>
      destruct (InflatePad.inf_loop_pad_ex iv flush w0) as (tq & EQ0 & _) end.
    rewrite EQ0 in X. cbv zeta in X. cbn [fst snd] in X.
    rewrite InflateHmBridge.went_W1M.
    destruct (inf_loop iv flush (InflateInvApi.W1M (iset_head s 0) (icall_of_zcall zc))) as [stop [s' c' r']].
    cbn [fst snd] in X |- *. rewrite InflatePad.tin_set_eq, InflatePad.wpad_eq in X. cbn [w_s w_c w_r] in X.
    destruct X as (LR & _). apply InflateInv.LRNGq_iff in LR. destruct LR as (_ & CI & RI & _).
    destruct CI as (_ & ClNO & _ & _ & _ & _ & _ & _ & _ & Coutb & _).
    destruct RI as (_ & _ & _ & Rpt & Rlf & Rpl & _ & Rout & Rol & _).
    change (ir_put (InflatePad.padr r')) with (ir_put r') in Rpt, Rpl, Rol.
    change (ir_left (InflatePad.padr r')) with (ir_left r') in Rlf, Rpl, Rout, Rol.
    change (ir_out (InflatePad.padr r')) with (ir_out r') in Rout, Rol.
    cbn [w_s w_c w_r]. split; [| lia].
    intros i Hi. apply Coutb. lia.
  Qed.

  Lemma car_lvpre : forall flush s zc wp, UIc (iset_head s 0) -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
    WCL s -> inf_loop iv flush (InflateHmBridge.went s zc) = (SLeave, wp) ->
    CAR (iset_mode (w_s (RESTORE wp)) MEM) -> CAR (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM).
  Proof.
    intros flush s zc wp U ZC N4 WC EL C.
    pose proof (exit_outb flush s zc U ZC N4 WC) as X. rewrite EL in X. cbv zeta in X. cbn [snd] in X.
    destruct X as (OB & P0 & L0 & O0 & N0).
    unfold InflateHmBridge.lv_pre. cbv zeta.
    destruct wp as [s1 c1 r1]. cbn [w_s w_c w_r] in OB, P0, L0, O0, N0 |- *. unfold RESTORE in C |- *. cbv zeta in C |- *.
    cbn [w_s w_c w_r] in C |- *.
    set (S := iset_bits (iset_hold s1 (ir_hold r1)) (ir_bits r1)) in *.
    assert (Eo : wrap32 (ir_out r1 - ic_avail_out (icset_avail_out (icset_next_out c1 (ir_put r1)) (ir_left r1)))
                 = ir_out r1 - ir_left r1) by (cbn; apply wrap32_id; lia).
    match goal with |- context [if ?b then _ else _] => destruct b end; cbv beta iota delta [fst snd].
    - apply car_mem_tc; [exact C| apply wrap64_range|].
      apply UPDATE_CHECK_range. apply Forall_forall. intros b Hb.
      revert Hb. rewrite ?Eo. cbn. intros Hb.
      match type of Hb with In b (arr_slice ?a ?o ?n) => apply (FillWinModel.arr_slice_In a o n b); [| exact Hb] end.
      intros i Hi. apply OB. rewrite (wrap32_id (ir_out r1 - ir_left r1)) in Hi by lia. lia.
    - match goal with |- CAR (iset_mode (iset_total S ?t) MEM) =>
        replace (iset_total S t) with (iset_check (iset_total S t) (is_check S)) by (clearbody S; destruct S; reflexivity) end.
      apply car_mem_tc; [exact C| apply wrap64_range|].
      destruct C as ((R & _) & _). destruct R as (SR & _). unfold SRNGq in SR. cbn in SR. tauto.
  Qed.
End Denied.

(* by rewriting, never by `change` over the leave's state: the kernel would evaluate its checksum update (icrc32_upd)
   on symbolic bytes when it re-checks the conversion *)
Lemma mode_length : forall t l m, iset_mode (iset_length t l) m = iset_length (iset_mode t m) l.
Proof. reflexivity. Qed.

(** ** ARM 20: CAR through inflate_hm, under any hooks *)
Theorem car_inflate : forall iv {St} (hooks : zhooks St) s zc flush hd st x st', iv_16 iv && iv_aux iv = true ->
  zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  InflateHead.inflate_hm iv hooks s zc flush hd st = MRet (x, st') -> CAR s -> CAR (fst (fst x)).
Proof.
  intros iv St hooks s zc flush hd st x st' H16 ZC N4 E C.
  destruct (inflateStateCheck s) eqn:Hc.
  { unfold InflateHead.inflate_hm in E. rewrite Hc in E. unfold sret in E. injection E as <- _. exact C. }
  pose proof C as (U & WC & Wb & L).
  destruct (InflateHmBridge.inflate_hm_bridge iv hooks s zc flush hd st x st' U ZC N4 WC E)
    as (ans & [B | (wh & wp & EL & SRl & D)]).
  - pose proof (car_p iv H16 ans s zc flush C ZC N4) as CP.
    destruct B as (B1 & B2 & B3 & _).
    exact (car_brel _ _ CP B1 B2 B3).
  - destruct D as (_ & Dx & Dp).
    pose proof (car_p iv H16 ans s zc flush C ZC N4) as CP.
    rewrite (inflate_p_leave iv ans s zc flush wp Hc EL), Dp in CP. cbn [fst] in CP.
    pose proof (car_lvpre iv flush s zc wp U ZC N4 WC EL CP) as CL.
    destruct (InflateHmBridge.srel_dead wh wp SRl) as (l & -> & Hl).
    rewrite Dx. cbn [fst]. rewrite InflateHmBridge.lv_pre_len. cbn [fst].
    rewrite mode_length.
    destruct Hl as [Hl| Hl].
    + rewrite Hl.
      replace (is_length (w_s wp)) with (is_length (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM)).
      * rewrite iset_length_eta. exact CL.
      * destruct (InflateHmBridge.lv_pre_fields wp) as (_ & _ & _ & _ & E5 & _). cbn [is_length iset_mode]. rewrite E5.
        destruct wp. reflexivity.
    + apply car_set_length; [exact CL| reflexivity| exact Hl].
Qed.
(* LIA_LEAK firewall (              ): InflateInvKit, loaded above, sets zify's division flag to false; every loader
   of this file gets back the value the arms run with *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
