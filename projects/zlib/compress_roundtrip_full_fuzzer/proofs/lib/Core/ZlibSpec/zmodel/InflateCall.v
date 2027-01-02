(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase ubsan_halts.ZlibSpec.zmodel.InflateGarbFast
  Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.ModelRel ubsan_halts.ZlibSpec.zmodel.InflateInvW
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvRun ubsan_halts.ZlibSpec.zmodel.InflateInvTab
  Core.ZlibSpec.zmodel.InflateInvKit Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvLoop
  Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflateLeave Core.ZlibSpec.zmodel.InflateRc Core.ZlibSpec.zmodel.InflateTin.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition IRCS : list Z := [Z_OK; Z_STREAM_END; Z_NEED_DICT; Z_STREAM_ERROR; Z_DATA_ERROR; Z_MEM_ERROR; Z_BUF_ERROR].

Lemma RL_lv_rc : forall flush r, RL (ir_ret r) -> In (lv_rc flush r) IRCS.
Proof.
  intros flush r H. unfold lv_rc, IRCS.
  destruct ((((lv_in r =? 0) && (lv_out r =? 0)) || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK)); [cbn; tauto|].
  destruct H as [-> | [-> | ->]]; cbn; tauto.
Qed.
Lemma RR_in : forall rc, RR rc -> In rc IRCS.
Proof. intros rc [-> | [-> | ->]]; cbn; tauto. Qed.

(* [comment removed for export] *)
Definition IPOST (zc : ZCall) (z : ZRet) : Prop :=
  zret_ok z
  /\ 0 <= zr_consumed z <= zlength (zc_input zc)
  /\ 0 <= zlength (zr_output z) <= zc_avail_out zc
  /\ In (zr_rc z) IRCS
  /\ ((zr_rc z = Z_NEED_DICT \/ zr_rc z = Z_MEM_ERROR \/ zr_rc z = Z_STREAM_ERROR)
      \/ (zs_total_out (zr_strm z) = wrap64 (zs_total_out (zc_strm zc) + zlength (zr_output z))
          /\ zs_total_in (zr_strm z) = wrap64 (zs_total_in (zc_strm zc) + zr_consumed z)))
  /\ (zr_rc z = Z_OK -> 0 < zr_consumed z \/ 0 < zlength (zr_output z)).

Lemma lv_rc_OK : forall flush r, lv_rc flush r = Z_OK -> lv_in r <> 0 \/ lv_out r <> 0.
Proof.
  intros flush r. unfold lv_rc.
  destruct (Z.eqb_spec (lv_in r) 0) as [E1|E1]; [| intros _; left; exact E1].
  destruct (Z.eqb_spec (lv_out r) 0) as [E2|E2]; [| intros _; right; exact E2].
  cbn [andb orb]. destruct (Z.eqb_spec (ir_ret r) Z_OK) as [E3|E3]; [intros X; discriminate X | intros X; exfalso; exact (E3 X)].
Qed.


(* ------------------------------------------------------------------ *)
(** ***         (E9z-model, (B') r6/r8): the leave keeps WCL            *)
(* ------------------------------------------------------------------ *)
(** at wbits 0 the loop is in HEAD (no output yet) or past BAD with no window (so wsize 0), so the leave neither updates
    nor allocates a window, and its tail keeps mode, wrap, wbits and the window *)
Lemma leave_tail_fstW : forall flush s c r, fst (leave_tail flush s c r) =
  (let out := wrap32 (ir_out r - ic_avail_out c) in
   let s := iset_total s (wrap64 (is_total s + out)) in
   if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0)
   then iset_check s (UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out))
   else s).
Proof. intros flush s c r. unfold leave_tail. cbv zeta. destruct (_ && _); reflexivity. Qed.

Lemma hb_keep : forall s h b, let s' := iset_bits (iset_hold s h) b in
  is_wrap s' = is_wrap s /\ is_wbits s' = is_wbits s /\ is_mode s' = is_mode s /\ is_window_blk s' = is_window_blk s
  /\ is_wsize s' = is_wsize s.
Proof. intros [] h b; cbn; repeat split; reflexivity. Qed.

Lemma tail_keep : forall flush s c r, let s' := fst (leave_tail flush s c r) in
  is_wrap s' = is_wrap s /\ is_wbits s' = is_wbits s /\ is_mode s' = is_mode s /\ is_window_blk s' = is_window_blk s.
Proof.
  intros flush s c r. cbv zeta. rewrite leave_tail_fstW. cbv zeta.
  destruct (_ && _); destruct s; repeat split; reflexivity.
Qed.

Lemma uw_core_keep : forall s src e c, is_wrap (uw_core s src e c) = is_wrap s /\ is_wbits (uw_core s src e c) = is_wbits s.
Proof. intros s src e c. destruct (uw_core_shape s src e c) as (ws & wh & wn & w & ->). destruct s; split; reflexivity. Qed.

Lemma fresh_keep : forall s b g, is_wrap (uw_fresh s b g) = is_wrap s /\ is_wbits (uw_fresh s b g) = is_wbits s.
Proof. intros [] b g; split; reflexivity. Qed.

Lemma mem_keep : forall s, is_wrap (iset_mode s MEM) = is_wrap s /\ is_wbits (iset_mode s MEM) = is_wbits s.
Proof. intros []; split; reflexivity. Qed.

(** the leave's state part keeps wrap and wbits on every path *)
Lemma leave_keeps : forall ans flush s c r,
  let s' := fst (fst (inf_leave_p ans flush (mkW s c r))) in is_wrap s' = is_wrap s /\ is_wbits s' = is_wbits s.
Proof.
  intros ans flush s c r. cbv zeta. unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r].
  pose proof (hb_keep s (ir_hold r) (ir_bits r)) as (H1 & H2 & _). cbv zeta in H1, H2.
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) in *. clearbody sR.
  destruct (leave_need flush sR (cRest c r) r); [destruct (is_window_blk sR); [| destruct ans as [[b g]|]] |]; cbn [fst].
  all: lazymatch goal with
       | |- context [fst (leave_tail ?f ?x ?c0 ?r0)] =>
           let T1 := fresh "T1" in let T2 := fresh "T2" in
           destruct (tail_keep f x c0 r0) as (T1 & T2 & _); cbv zeta in T1, T2; rewrite T1, T2
       | |- _ => idtac
       end.
  all: rewrite ?(proj1 (uw_core_keep _ _ _ _)), ?(proj2 (uw_core_keep _ _ _ _)),
                ?(proj1 (fresh_keep _ _ _)), ?(proj2 (fresh_keep _ _ _)), ?(proj1 (mem_keep _)), ?(proj2 (mem_keep _)).
  all: split; assumption.
Qed.

Lemma leave_wcl : forall ans flush s c r,
  (is_wsize s = 0 \/ is_wsize s = arr_len (is_window s)) -> (arr_len (is_window s) = 0 <-> is_window_blk s = None) ->
  WCLX (mkW s c r) -> WCL (fst (fst (inf_leave_p ans flush (mkW s c r)))).
Proof.
  intros ans flush s c r Hws WIff [W D]. cbn [w_s w_r] in W, D.
  pose proof (leave_keeps ans flush s c r) as [Kw Kb]. cbv zeta in Kw, Kb.
  intros Hb. rewrite Kb in Hb.
  destruct (W Hb) as (Ww & M & B).
  assert (Hz : is_wsize s = 0) by (destruct Hws as [X|X]; [exact X | rewrite X; apply WIff; exact B]).
  unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r].
  pose proof (hb_keep s (ir_hold r) (ir_bits r)) as (Hr & _ & Hm & Hk & Hs). cbv zeta in Hr, Hm, Hk, Hs.
  pose proof (cRest_facts c r) as (_ & _ & _ & Kao & _).
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) in *. clearbody sR.
  assert (LN : leave_need flush sR (cRest c r) r = false).
  { unfold leave_need. rewrite Kao, Hs, Hm, Hz. cbn [Z.eqb negb orb].
    destruct M as [M|M].
    - rewrite (D ltac:(rewrite M; unfold HEAD, DICT; lia)), Z.eqb_refl. reflexivity.
    - replace (is_mode s <? BAD) with false by (symmetry; apply Z.ltb_ge; exact M).
      destruct (negb _); reflexivity. }
  rewrite LN. cbn [fst].
  destruct (tail_keep flush sR (cRest c r) r) as (T1 & _ & T3 & T4). cbv zeta in T1, T3, T4.
  rewrite T1, T3, T4, Hr, Hm, Hk. exact (conj Ww (conj M B)).
Qed.

Section Call.
  Variable iv : ivariant.

  (* [comment removed for export] *)
  Lemma inflate_p_W1M : forall ans st zc flush,
    inflateStateCheck st = false ->
    inflate_p iv ans st zc flush =
      let '(stop, w) := inf_loop iv flush (W1M st (icall_of_zcall zc)) in
      match stop with
      | SRet rc => ((w_s w, zret_of_icall (w_c w) rc), None)
      | SLeave => inf_leave_p ans flush w
      end.
  Proof.
    intros ans st zc flush Hc. unfold inflate_p. rewrite Hc. unfold W1M, s_entryM, LOAD, wset_r. cbn.
    destruct (is_mode st =? TYPE); reflexivity.
  Qed.

  Theorem inflate_p_post : forall ans s zc flush,
    UI s -> zcall_ok zc -> WCL s ->
    let '(p, asked) := inflate_p iv ans s zc flush in
    UI (fst p) /\ IPOST zc (snd p).
  Proof.
    intros ans s zc flush U ZC WC.
    pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
    destruct (inflateStateCheck s) eqn:Hc.
    - unfold inflate_p. rewrite Hc. cbn [fst snd]. split; [exact U|].
      destruct ZC as (_ & _ & _ & Zti & Zto & Zad & Zdt). unfold IPOST, zret_ok, IRCS. cbn.
      rewrite arr_slice_length. pose proof (zlength_nonneg (zc_input zc)).
      split; [repeat split; lia|]. split; [lia|]. split; [lia|]. split; [cbn; tauto|]. split; [left; right; right; reflexivity|].
      intros X; discriminate X.
    - rewrite (inflate_p_W1M ans s zc flush Hc).
      pose proof (ui_entry s zc U ZC WC) as PI.
      pose proof (inf_loop_exit iv flush _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI) as X.
      pose proof (inf_loop_rc iv flush _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI ltac:(left; reflexivity)) as RC.
      cbv zeta in X, RC. destruct (inf_loop iv flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']] eqn:EQL. cbn [fst snd w_s w_c w_r] in X, RC |- *.
      destruct X as (LR & SI & BI & CK & EQ).
      pose proof (inf_loop_tin iv flush (W1M s (icall_of_zcall zc))) as TI. rewrite EQL in TI. cbn [fst snd] in TI. unfold tinw, W1M in TI. cbn [w_c] in TI.
      replace (ic_total_in (icall_of_zcall zc)) with (zs_total_in (zc_strm zc)) in TI by reflexivity.
      pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (_ & CI & RI & _ & CR). unfold CROSS in CR.
      destruct CI as (ClNI & ClNO & Cni & Cai & Cnai & Cno & Cao & Cnao & _). destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & _).
      destruct stop as [|rc].
      + (* [14] a leave keeps total_in (the 1.4 need-dictionary return is a return, not a leave) *)
        specialize (TI ltac:(discriminate)).
        pose proof (leave_p_ui ans flush _ _ _ _ s' c' r' HNI HNO (conj LR (conj SI (conj BI CK)))) as L.
        destruct (inf_leave_p ans flush (mkW s' c' r')) as [[s2 z] asked]. cbn [fst snd] in L |- *.
        destruct L as (U2 & ZR & C1 & O1 & RCZ). split; [exact U2|].
        split; [exact ZR|]. rewrite C1, O1. split; [lia|]. split; [lia|].
        destruct RCZ as [(-> & TO & TN) | ->].
        * split; [apply RL_lv_rc; exact RC|]. split.
          { right. rewrite TO, TN, TI. unfold lv_out, lv_in. rewrite CR, Rin. split; [reflexivity | f_equal; lia]. }
          intros R0. destruct (lv_rc_OK flush r' R0) as [E|E]; unfold lv_in, lv_out in E; [left; lia | right; lia].
        * split; [cbn; tauto|]. split; [left; right; left; reflexivity|]. intros X; discriminate X.
      + cbn [fst snd w_s w_c w_r]. destruct (EQ rc eq_refl) as [Eh Eb].
        destruct (ret_ui _ _ _ _ (mkW s' c' r') rc (conj LR (conj SI (conj BI CK))) Eh Eb) as [U2 ZR]. cbn [w_s w_c] in U2, ZR.
        split; [exact U2|]. split; [exact ZR|].
        unfold zret_of_icall. cbn [zr_consumed zr_output zr_rc]. rewrite arr_slice_length.
        split; [lia|]. split; [lia|]. split; [apply RR_in; exact RC|]. split; [left; exact RC|].
        intros R0. exfalso. destruct RC as [E|[E|E]]; rewrite E in R0; discriminate R0.
  Qed.
  (*         (E9z-model, (B') r6/r8): inflate_p keeps WCL (the plain family's postw; its leave by leave_wcl) *)
  Theorem inflate_p_wcl : forall ans s zc flush,
    UI s -> zcall_ok zc -> WCL s -> WCL (fst (fst (inflate_p iv ans s zc flush))).
  Proof.
    intros ans s zc flush U ZC W.
    pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
    destruct (inflateStateCheck s) eqn:Hc.
    - unfold inflate_p. rewrite Hc. cbn [fst]. exact W.
    - rewrite (inflate_p_W1M ans s zc flush Hc).
      pose proof (ui_entry s zc U ZC W) as PI.
      pose proof (inf_loop_exit iv flush _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI) as X.
      pose proof (inf_loop_exit_wcl iv flush _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI) as XW.
      cbv zeta in X. destruct (inf_loop iv flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. cbn [fst snd] in X, XW |- *.
      destruct X as (LR & _).
      destruct stop as [|rc].
      + apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _). unfold WINV in WI. destruct WI as (WL & _ & WNiff & Wsz).
        apply leave_wcl; [rewrite WL; exact Wsz | rewrite WL; exact WNiff | exact XW].
      + cbn [fst w_s]. exact (proj1 XW).
  Qed.
End Call.
