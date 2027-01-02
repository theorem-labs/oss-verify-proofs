(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IRealSL — the inflate-facts layer at IRealS: the invariant, the junk congruence, the bounds and the window
      ask that the M lineage's inflate halves cite (         ,           ;        's split       , F1 / F2 / F3 / F6;
                item 2 /        item 3)

    IRealS's inflate is spec/zmodel's [inflate_p ivar_ref], its denied-window arm [IRealS.inflate_den], its reset
    [Inflate.inflateReset ivar_ref], its init [init31]. Over those:
    - [INVz]: GzI/IRepS's [smodS] (the instance's zri carries it: UI, WCL, bits <= 39, LXSw), wrap 6 and wbits 15;
    - [IEQz]:            's [InflateIeq.SEQ], the twin relation of the instance's srepS and of            's congruences;
    - [ZCz]: the call facts the invariant's step takes (zcall_ok, and room for inflate's 4-byte padded read).
    F1 (INVz: init31, reset, inflate_p, inflate_den, the state check), F2 (IEQz: init31, reset, inflate_p at two
    answers of the same block, inflate_den), F3 (InflateCall.IPOST: consumed <= avail_in, output <= avail_out, the
    return codes, the totals, progress at Z_OK), F6 (the window ask is 32768). Assembled from spec/zmodel (InflateCall,
    InflateSmodR, InflateIeqHarness) and GzI (IInitS / IInitSm, IResetM / IResetSm, IRealSPost, IRealSCong); new here:
    GzI/IRealSWb (wbits 15 at ivar_ref) and SEQ at init31. F4 / F5 are GzI/IRealSLP / IRealSLF. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflatePHead
  Core.ZlibSpec.zmodel.InflateIeq Core.ZlibSpec.zmodel.InflateIeqApi Core.ZlibSpec.zmodel.InflateIeqHarness
  Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateCall
  Core.ZlibSpec.zmodel.InflateCarDef Core.ZlibSpec.zmodel.InflateSmodR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzI.IRepS Core.GzI.IResetM
  Core.GzI.IResetSm Core.GzI.IInitS Core.GzI.IInitSm Core.GzI.IRealSPost Core.GzI.IRealSCong Core.GzI.IRealSWb.
Local Open Scope Z_scope.

Definition INVz (s : inflate_state) : Prop := IRepS.smodS s /\ is_wrap s = 6 /\ is_wbits s = 15.
Definition IEQz : inflate_state -> inflate_state -> Prop := InflateIeq.SEQ.
Definition ZCz (zc : ZCall) : Prop := InflateInvCall.zcall_ok zc /\ zlength (zc_input zc) + 4 < 2 ^ 32.

(** the pieces of INVz *)
Lemma INVz_UI : forall s, INVz s -> InflateInvCall.UI s.          Proof. intros s ((U & _) & _). exact U. Qed.
Lemma INVz_WCL : forall s, INVz s -> InflateInvW.WCL s.           Proof. intros s ((_ & W & _) & _). exact W. Qed.

(** ** F1: the invariant *)
Lemma INVz_check : forall s, INVz s -> inflateStateCheck s = false.
Proof. intros s (S & _). exact (IResetSm.check_of_smodS s S). Qed.

Lemma ww_rr : forall X, is_wrap (IResetM.rk_upd (IResetM.rw_upd X)) = is_wrap X
  /\ is_wbits (IResetM.rk_upd (IResetM.rw_upd X)) = is_wbits X.
Proof. intros X. IResetM.rkp. IResetM.rwp. split; reflexivity. Qed.

Lemma INVz_init31 : forall j, INVz (fst (init31 j)).
Proof.
  intros j. pose proof (IInitSm.lxs_init31 j) as [B X].
  pose proof (IInitS.init31_facts j) as (W6 & _ & _ & B15 & _).
  rewrite IInitS.init31_eq in B, X |- *. cbn [fst] in B, X |- *.
  destruct (ww_rr (init31_pre j)) as [E1 E2].
  split; [split; [exact (IInitS.ui_init31 j)| split; [exact (IInitS.wcl_init31 j)| split; [exact B| exact X]]]|].
  rewrite E1, E2. split; [exact W6| exact B15].
Qed.

Lemma INVz_reset : forall s z, INVz s -> INVz (fst (fst (inflateReset ivar_ref s z))).
Proof.
  intros s z H. pose proof (INVz_check s H) as CK. destruct H as (S & W6 & B15).
  rewrite (IResetM.r_model ivar_ref s z eq_refl CK). cbn [fst].
  destruct (ww_rr s) as [E1 E2].
  split; [exact (IResetSm.smodS_reset ivar_ref s z eq_refl CK S)|]. rewrite E1, E2. split; assumption.
Qed.

Lemma INVz_inflate : forall ans s zc fl, INVz s -> ZCz zc -> INVz (fst (fst (inflate_p ivar_ref ans s zc fl))).
Proof.
  intros ans s zc fl ((U & W & B & X) & W6 & B15) (ZC & N4).
  pose proof (InflateSmodR.smod_inflate_ref ans s zc fl U W B X ZC N4) as S'. cbv zeta in S'.
  destruct (IRealSWb.inflate_p_wb15 ivar_ref eq_refl ans s zc fl B15) as [E2 E1].
  split; [exact S'|]. rewrite E1, E2. split; [exact W6| reflexivity].
Qed.

(** inflate_den's state: inflate_p's loop, then (at a leave) lv_preI and mode MEM *)
Lemma lv_preI_ww : forall w, is_wrap (fst (lv_preI w)) = is_wrap (w_s w) /\ is_wbits (fst (lv_preI w)) = is_wbits (w_s w).
Proof.
  intros [s c r]. unfold lv_preI, RESTORE. cbv zeta. cbn [w_s w_c w_r].
  match goal with |- context [if ?b then _ else _] => destruct b end; cbn; split; reflexivity.
Qed.

Lemma inflate_den_entry : forall iv s zc flush, inflateStateCheck s = false ->
  inflate_den iv s zc flush =
    let '(stop, w) := inf_loop iv flush (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)) in
    match stop with
    | SRet rc => (w_s w, zret_of_icall (w_c w) rc)
    | SLeave => let '(s', c') := lv_preI w in (iset_mode s' MEM, zret_of_icall c' Z_MEM_ERROR)
    end.
Proof. intros iv s zc flush Hc. unfold inflate_den. rewrite Hc. reflexivity. Qed.

Lemma iset_mode_ww : forall s m, is_wbits (iset_mode s m) = is_wbits s /\ is_wrap (iset_mode s m) = is_wrap s.
Proof. intros [] m; split; reflexivity. Qed.

Lemma inflate_den_wb15 : forall s zc fl, is_wbits s = 15 ->
  is_wbits (fst (inflate_den ivar_ref s zc fl)) = 15 /\ is_wrap (fst (inflate_den ivar_ref s zc fl)) = is_wrap s.
Proof.
  intros s zc fl Hb. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_den. rewrite Hc. cbn [fst]. split; [exact Hb| reflexivity].
  - rewrite (inflate_den_entry ivar_ref s zc fl Hc).
    pose proof (IRealSWb.inf_loop_wb15 ivar_ref eq_refl fl (is_wrap s) _ (IRealSWb.wb15_entry s zc Hb)) as X.
    destruct (inf_loop ivar_ref fl _) as [[|rc] w']; cbn [snd] in X.
    + pose proof (lv_preI_ww w') as [E1 E2]. destruct (lv_preI w') as [s' c']. cbn [fst] in E1, E2 |- *.
      destruct X as [Xb Xw]. destruct (iset_mode_ww s' MEM) as [M1 M2]. rewrite M1, M2.
      split; [rewrite E2; exact Xb| rewrite E1; exact Xw].
    + cbn [fst]. exact X.
Qed.

Lemma INVz_den : forall s zc fl, INVz s -> ZCz zc -> snd (inflate_p ivar_ref None s zc fl) <> None ->
  INVz (fst (inflate_den ivar_ref s zc fl)).
Proof.
  intros s zc fl ((U & W & B & X) & W6 & B15) (ZC & N4) ASK.
  pose proof (IRealSPost.smod_inflate_den s zc fl U W B X ZC N4 ASK) as S'. cbv zeta in S'.
  destruct (inflate_den_wb15 s zc fl B15) as [E2 E1].
  split; [exact S'|]. rewrite E1, E2. split; [exact W6| reflexivity].
Qed.

(** ** F2: the junk congruence *)
(** over variable pre-states (so no two junk-filled records are compared by conversion; IInitSm's lxs_rr style) *)
Lemma seq_rr : forall X1 X2,
  is_wrap X1 = 6 -> is_wrap X2 = 6 -> is_wbits X1 = 15 -> is_wbits X2 = 15 ->
  is_window_blk X1 = None -> is_window_blk X2 = None -> arr_len (is_window X1) = 0 -> arr_len (is_window X2) = 0 ->
  arr_len (is_lens X2) = arr_len (is_lens X1) -> arr_len (is_work X2) = arr_len (is_work X1) ->
  arr_len (is_codes X2) = arr_len (is_codes X1) -> is_self_blk X2 = is_self_blk X1 ->
  IEQz (IResetM.rk_upd (IResetM.rw_upd X1)) (IResetM.rk_upd (IResetM.rw_upd X2)).
Proof.
  intros X1 X2 W1 W2 B1 B2 N1 N2 L1 L2 A1 A2 A3 SB.
  unfold IEQz, InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq, InflateIeq.WDW.
  IResetM.rkp. IResetM.rwp.
  rewrite ?W1, ?W2, ?N1, ?N2, ?L1, ?L2, ?B1, ?B2, ?A1, ?A2, ?A3, ?SB. cbv beta iota.
  unfold InflateIeq.live_check, InflateIeq.live_length, InflateIeq.hlen_live, InflateIeq.live_offset,
    InflateIeq.live_was, InflateIeq.live_extra, InflateIeq.live_lenbits, InflateIeq.live_distbits,
    InflateIeq.live_dyn, InflateIeq.live_codes.
  repeat match goal with |- _ /\ _ => split end.
  all: try reflexivity.
  all: try (intros X; discriminate X).
  all: try (intros X; vm_compute in X; discriminate X).
  all: try (intros X; vm_compute in X; destruct X as [X|X]; discriminate X).
  all: try (intros i Hi; exfalso; lia).
  all: try (intros _ i Hi; exfalso; lia).
  all: try (intros i Hi0 Hi; exfalso; lia).
  all: try lia.
  all: try (left; reflexivity).
  all: try (intros X; exfalso; lia).
Qed.

Lemma self_blk_init31 : forall j, is_self_blk (init31_pre j) = IB_STATE.
Proof. intros j. reflexivity. Qed.

Lemma IEQz_init31 : forall j1 j2, IEQz (fst (init31 j1)) (fst (init31 j2)).
Proof.
  intros j1 j2. rewrite !IInitS.init31_eq. cbn [fst].
  pose proof (IInitS.init31_facts j1) as (W1 & N1 & L1 & B1 & A1 & A2 & A3).
  pose proof (IInitS.init31_facts j2) as (W2 & N2 & L2 & B2 & C1 & C2 & C3).
  apply seq_rr; try assumption.
  all: rewrite ?A1, ?C1, ?A2, ?C2, ?A3, ?C3, ?self_blk_init31; reflexivity.
Qed.

Lemma IEQz_reset : forall s1 s2 z1 z2, INVz s1 -> IEQz s1 s2 ->
  IEQz (fst (fst (inflateReset ivar_ref s1 z1))) (fst (fst (inflateReset ivar_ref s2 z2))).
Proof.
  intros s1 s2 z1 z2 H SQ. pose proof (INVz_check s1 H) as C1.
  assert (C2 : inflateStateCheck s2 = false).
  { unfold inflateStateCheck in *. rewrite (InflateIeqApi.SEQ_mode s1 s2 SQ). exact C1. }
  rewrite (IResetM.r_model ivar_ref s1 z1 eq_refl C1), (IResetM.r_model ivar_ref s2 z2 eq_refl C2). cbn [fst].
  exact (IResetM.seq_reset s1 s2 SQ).
Qed.

(** IRealS's two window answers (none, or block b with any bytes) are the harness oracle's answers *)
Definition ho_none : horacle := mkHO (fun _ => true) (fun _ _ => 0) (fun _ => iz0).
Definition ho_grant (g : Z -> Z) : horacle := mkHO (fun _ => false) (fun _ => g) (fun _ => iz0).
Lemma hans_none : forall n, hans ho_none n = None.      Proof. intros n. reflexivity. Qed.
Lemma hans_grant : forall (g : Z -> Z) (b : blk), hans (ho_grant g) (Z.of_N b) = Some (b, g).
Proof. intros g b. unfold hans, hgrant. cbn [ho_fail ho_garb ho_grant]. rewrite N2Z.id. reflexivity. Qed.

Lemma IEQz_inflate : forall a1 a2 s1 s2 zc d fl, InflateIeqHarness.AQ a1 a2 -> INVz s1 -> InflateInvCall.zcall_ok zc ->
  IEQz s1 s2 ->
  snd (inflate_p ivar_ref a2 s2 (InflateIeqApi.zc_dt zc d) fl) = snd (inflate_p ivar_ref a1 s1 zc fl)
  /\ InflateIeqApi.RZS (fst (inflate_p ivar_ref a1 s1 zc fl)) (fst (inflate_p ivar_ref a2 s2 (InflateIeqApi.zc_dt zc d) fl)).
Proof.
  intros a1 a2 s1 s2 zc d fl A H ZC SQ. pose proof (INVz_UI s1 H) as U. pose proof (INVz_WCL s1 H) as W.
  destruct a1 as [[b1 g1]|], a2 as [[b2 g2]|]; cbn [InflateIeqHarness.AQ] in A; try contradiction.
  - subst b2. rewrite <- (hans_grant g1 b1), <- (hans_grant g2 b1).
    exact (InflateIeqHarness.inflate_p_cong (ho_grant g1) (ho_grant g2) (Z.of_N b1) s1 s2 zc d fl
             (fun _ => eq_refl) U ZC W SQ).
  - rewrite <- (hans_none 0).
    exact (InflateIeqHarness.inflate_p_cong ho_none ho_none 0 s1 s2 zc d fl (fun _ => eq_refl) U ZC W SQ).
Qed.

Lemma IEQz_den : forall s1 s2 zc d fl, INVz s1 -> InflateInvCall.zcall_ok zc -> IEQz s1 s2 ->
  InflateIeqApi.RZS (inflate_den ivar_ref s1 zc fl) (inflate_den ivar_ref s2 (InflateIeqApi.zc_dt zc d) fl).
Proof.
  intros s1 s2 zc d fl H ZC SQ.
  exact (IRealSCong.inflate_den_cong s1 s2 zc d fl (INVz_UI s1 H) ZC (INVz_WCL s1 H) SQ).
Qed.

(** the same call on both sides: zc_dt at the call's own data_type is the call *)
Lemma zc_dt_self : forall zc, InflateIeqApi.zc_dt zc (zs_data_type (zc_strm zc)) = zc.
Proof. intros [inp ao [ti to ad dt msg]]. reflexivity. Qed.

(** ** F3: the call's post (bounds, return codes, totals, progress at Z_OK) *)
Lemma inflate_post : forall ans s zc fl, INVz s -> InflateInvCall.zcall_ok zc ->
  InflateCall.IPOST zc (snd (fst (inflate_p ivar_ref ans s zc fl))).
Proof.
  intros ans s zc fl H ZC.
  pose proof (InflateCall.inflate_p_post ivar_ref ans s zc fl (INVz_UI s H) ZC (INVz_WCL s H)) as P.
  destruct (inflate_p ivar_ref ans s zc fl) as [p asked]. exact (proj2 P).
Qed.

Lemma inflate_bounds : forall ans s zc fl, INVz s -> InflateInvCall.zcall_ok zc ->
  let zr := snd (fst (inflate_p ivar_ref ans s zc fl)) in
  0 <= zr_consumed zr <= zlength (zc_input zc) /\ 0 <= zlength (zr_output zr) <= zc_avail_out zc.
Proof.
  intros ans s zc fl H ZC. cbv zeta. pose proof (inflate_post ans s zc fl H ZC) as (_ & C & O & _). split; assumption.
Qed.

Lemma den_post : forall s zc fl, INVz s -> InflateInvCall.zcall_ok zc ->
  InflateCall.IPOST zc (snd (inflate_den ivar_ref s zc fl)).
Proof.
  intros s zc fl H ZC. exact (proj2 (IRealSPost.inflate_den_post ivar_ref s zc fl (INVz_UI s H) ZC (INVz_WCL s H))).
Qed.

Lemma den_bounds : forall s zc fl, INVz s -> InflateInvCall.zcall_ok zc ->
  let zr := snd (inflate_den ivar_ref s zc fl) in
  0 <= zr_consumed zr <= zlength (zc_input zc) /\ 0 <= zlength (zr_output zr) <= zc_avail_out zc.
Proof.
  intros s zc fl H ZC. cbv zeta. pose proof (den_post s zc fl H ZC) as (_ & C & O & _). split; assumption.
Qed.

(** ** F6: the window ask *)
Lemma window_ask : forall ans s zc fl n, INVz s -> snd (inflate_p ivar_ref ans s zc fl) = Some n -> n = 32768.
Proof.
  intros ans s zc fl n (_ & _ & B15) E. exact (IRealSWb.inflate_p_ask15 ivar_ref eq_refl ans s zc fl n B15 E).
Qed.
