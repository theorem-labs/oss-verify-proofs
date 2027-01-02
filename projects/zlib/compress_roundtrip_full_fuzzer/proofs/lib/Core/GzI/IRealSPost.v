(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(** * GzI.IRealSPost — six post facts of IRealS.inflate_den, in the shapes of inflate_p's that P5's R case uses
      (       ,           ;                ask D1-D6, pc-inflate       )

    inflate_den runs inflate_p's loop, and at a SLeave returns lv_preI's state and call with mode MEM and
    Z_MEM_ERROR ([IRealSCong.den_leave]).  [den_leave_eq]: that state is InflateLeave's [fin_s] of the restored state
    (total, check) with mode MEM, and the call is [fin_c] of the restored call (totals, adler, data_type).  Each D below
    is its inflate_p twin's proof with that leave in place of [inf_leave_p]:
    - D1 [inflate_den_post] (InflateCall.inflate_p_post): UI, and IPOST by its MEM disjunct;
    - D2 [smod_inflate_den] (InflateSmodR.smod_inflate_ref): UI, WCL, bits <= 39, LXSw, with ONE MORE PREMISE, that
      the call asked for a window ([snd (inflate_p ivar_ref None s zc flush) <> None]).  Without it LXSw is false:
      a loop that leaves at HEAD with wbits 0 (no input yet) ends at mode MEM here, and LXN allows wbits 0 only at
      HEAD / BAD / SYNC.  The binary reaches MEM only when updatewindow's malloc fails, that is, only when the
      window was asked; P5's denied branch is that case;
    - D3 [inflate_den_uic] (InfcCall.postc): UIc;
    - D4 [infl_result_den_uic] (InflateResultR.infl_result_ok_uic): the result's ranges, output bytes, msg;
    - D5 [inflate_den_wn] (InflatePostR.inflate_p_wn): wrap kept, mode not SYNC;
    - D6 [inflate_den_wl] (InflateWinLenR.inflate_p_wl_none): the window's length kept.
    D1 and D3-D6 hold at any variant; D2 at ivar_ref (the loop's LXN needs iv_16 = false). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase ubsan_halts.ZlibSpec.zmodel.InflateGarbFast
  Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.ModelRel ubsan_halts.ZlibSpec.zmodel.InflateInvW
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvRun ubsan_halts.ZlibSpec.zmodel.InflateInvTab
  Core.ZlibSpec.zmodel.InflateInvKit Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvLoop
  Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflateLeave Core.ZlibSpec.zmodel.InflateRc Core.ZlibSpec.zmodel.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateInvC
  Core.ZlibSpec.zmodel.InflatePad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InfcLoop
  Core.ZlibSpec.zmodel.InfcCall Core.ZlibSpec.zmodel.InflateTin Core.ZlibSpec.zmodel.InflateResultOk
  Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflatePostR Core.ZlibSpec.zmodel.InflateWinLenR
  Core.ZlibSpec.zmodel.InflateLxsFrame Core.ZlibSpec.zmodel.InflateLxsFrameR Core.ZlibSpec.zmodel.InflateCarDef
  Core.ZlibSpec.zmodel.InflateCarInflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS Core.GzI.IRealSCong.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* ------------------------------------------------------------------------- *)
(* The denied leave                                                           *)
(* ------------------------------------------------------------------------- *)

Transparent UPDATE_CHECK_bytes.
(** the denied leave: InflateLeave.leave_tail_eq's state and call, mode MEM, Z_MEM_ERROR *)
Lemma den_leave_eq : forall s c r, 0 <= lv_out r < 2 ^ 32 ->
  den_leave (mkW s c r) =
  (let sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r) in
   (iset_mode (fin_s sR (wrap64 (is_total sR + lv_out r)) (lv_ck c r sR)) MEM,
    zret_of_icall (fin_c (cRest c r) (wrap64 (ic_total_in c + wrap32 (lv_in r))) (wrap64 (ic_total_out c + lv_out r))
                     (lv_ad c r sR) (dtv sR)) Z_MEM_ERROR)).
Proof.
  intros s c r Ho. unfold den_leave, lv_preI. rewrite RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
  unfold lv_ck, lv_ad, lv_upd, lv_bytes, dtv, fin_s, fin_c, UPDATE_CHECK_bytes, cRest.
  destruct c; cbn -[Z.add Z.sub Z.mul Z.eqb Z.land Z.ltb wrap64 wrap32 iadler32_upd icrc32_upd arr_slice Z.pow lv_out lv_in].
  change (ir_out r - ir_left r) with (lv_out r). change (ir_in r - ir_have r) with (lv_in r).
  rewrite !(wrap32_id (lv_out r)) by lia.
  destruct s; cbn -[Z.add Z.sub Z.mul Z.eqb Z.land Z.ltb wrap64 wrap32 iadler32_upd icrc32_upd arr_slice Z.pow lv_out lv_in].
  destruct (negb (Z.land is_wrap 4 =? 0) && negb (lv_out r =? 0));
    cbn -[Z.add Z.sub Z.mul Z.eqb Z.land Z.ltb wrap64 wrap32 iadler32_upd icrc32_upd arr_slice Z.pow lv_out lv_in];
    reflexivity.
Qed.

(** the denied leave's state fields *)
Lemma den_state_facts : forall s c r,
  let t := fst (den_leave (mkW s c r)) in
  is_wrap t = is_wrap s /\ is_wbits t = is_wbits s /\ is_window t = is_window s /\ is_window_blk t = is_window_blk s
  /\ is_wsize t = is_wsize s /\ is_flags t = is_flags s /\ is_havedict t = is_havedict s /\ is_mode t = MEM
  /\ is_bits t = ir_bits r.
Proof.
  intros s c r. cbv zeta. destruct s. unfold den_leave, lv_preI. rewrite RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
  cbn -[Z.add Z.sub Z.mul Z.eqb Z.land Z.ltb wrap64 wrap32 iadler32_upd icrc32_upd arr_slice Z.pow].
  destruct (_ && _); cbn; repeat split; reflexivity.
Qed.

(** the gzip header pointer does not reach the leave (InflatePHead.inf_leave_p_head's twin) *)
Lemma den_leave_head : forall w h,
  den_leave (InflatePHead.whd w h) = (iset_head (fst (den_leave w)) h, snd (den_leave w)).
Proof.
  intros [s c r] h. unfold InflatePHead.whd. cbn [w_s w_c w_r]. destruct s.
  unfold den_leave, lv_preI. rewrite !RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
  cbn -[Z.add Z.sub Z.mul Z.eqb Z.land Z.ltb wrap64 wrap32 iadler32_upd icrc32_upd arr_slice Z.pow].
  destruct (_ && _); reflexivity.
Qed.
Opaque UPDATE_CHECK_bytes.

(** the state part on the padded and the plain exit record (InfcCall.leave_state_pad's twin) *)
Lemma den_state_pad : forall s c r, 0 <= lv_out (padr r) < 2 ^ 32 ->
  fst (den_leave (mkW s (padc c) (padr r))) = fst (den_leave (mkW s c r)).
Proof.
  intros s c r Ho. assert (Ho' : 0 <= lv_out r < 2 ^ 32) by (destruct r; exact Ho).
  rewrite (den_leave_eq s (padc c) (padr r) Ho), (den_leave_eq s c r Ho'). cbn [fst]. destruct c, r. reflexivity.
Qed.

(** the call entry, as InflatePHead.inflate_p_entry *)
Lemma inflate_den_entry : forall iv s zc flush, inflateStateCheck s = false ->
  inflate_den iv s zc flush =
    let '(stop, w) := inf_loop iv flush (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)) in
    match stop with SRet rc => (w_s w, zret_of_icall (w_c w) rc) | SLeave => den_leave w end.
Proof. intros iv s zc flush Hc. unfold inflate_den. rewrite Hc. reflexivity. Qed.

Lemma wentry_s : forall st c, w_s (InflatePHead.wentry st c) = st.
Proof. reflexivity. Qed.
Lemma is_mode_set : forall s m, is_mode (iset_mode s m) = m.
Proof. intros [] m. reflexivity. Qed.
Lemma is_wrap_set_mode : forall s m, is_wrap (iset_mode s m) = is_wrap s.
Proof. intros [] m. reflexivity. Qed.
Lemma is_window_set_mode : forall s m, is_window (iset_mode s m) = is_window s.
Proof. intros [] m. reflexivity. Qed.

Lemma inflate_den_head : forall iv s zc flush h,
  inflate_den iv (iset_head s h) zc flush = (iset_head (fst (inflate_den iv s zc flush)) h, snd (inflate_den iv s zc flush)).
Proof.
  intros iv s zc flush h. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_den. change (inflateStateCheck (iset_head s h)) with (inflateStateCheck s). rewrite Hc. reflexivity.
  - assert (Hc' : inflateStateCheck (iset_head s h) = false) by exact Hc.
    rewrite (inflate_den_entry iv (iset_head s h) zc flush Hc'), (inflate_den_entry iv s zc flush Hc).
    rewrite InflatePHead.sent_head, InflatePHead.wentry_head, InflatePHead.inf_loop_head.
    destruct (inf_loop iv flush (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc))) as [[|rc] w];
      cbn [fst snd].
    + apply den_leave_head.
    + reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The leave's UI / UIc (InflateLeave.leave_p_ui / InfcCall.leave_p_uic)      *)
(* ------------------------------------------------------------------------- *)

Theorem den_leave_ui : forall NI NO WN TOT0 s c r,
  0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> XPOST NI NO WN TOT0 (mkW s c r) ->
  let p := den_leave (mkW s c r) in
  UI (fst p) /\ zret_ok (snd p) /\ zr_consumed (snd p) = ir_next r /\ zlength (zr_output (snd p)) = ir_put r
  /\ zr_rc (snd p) = Z_MEM_ERROR.
Proof.
  intros NI NO WN TOT0 s c r HNI HNO (LR & SI & BI & CK). cbn [w_s] in SI, CK.
  pose proof LR as LR0. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
  pose proof SR as SR0. unfold SRNGq in SR.
  destruct SR as (Smode & Slast & Swrap & Shd & Sflags & Sdmax & Scheck & Stotal & Swbits & Swsize & Swhave & Swnext
                  & Shold & Sbits & _).
  apply wbh_in in Swbits. destruct Swbits as [Swbits Swb23].
  pose proof CI as CI0. unfold CINV in CI.
  destruct CI as (ClNI & ClNO & Cni & Cai & Cnai & Cno & Cao & Cnao & Cinb & Coutb & Cti & Cto & Cad & Cdt).
  pose proof RI as RI0. unfold RINV in RI.
  destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & Rbits & Rhold).
  unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
  assert (Hhold64 : 0 <= ir_hold r < 2 ^ 64).
  { split; [lia|]. eapply Z.lt_le_trans; [apply (proj2 Rhold)|]. apply Z.pow_le_mono_r; lia. }
  assert (Hout : 0 <= lv_out r < 2 ^ 32) by (unfold lv_out; lia).
  cbv zeta. rewrite (den_leave_eq s c r Hout). cbv zeta. cbn [fst snd].
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  pose proof (hb_facts s (ir_hold r) (ir_bits r))
    as (Qhold & Qbits & Qwblk & Qwin & Qwbits & Qwsize & Qwhave & Qwnext & Qcore & Qcheck).
  fold sR in Qhold, Qbits, Qwblk, Qwin, Qwbits, Qwsize, Qwhave, Qwnext, Qcore, Qcheck.
  assert (SRr : SRNGq sR) by (apply SRNGq_restore; [exact SR0 | exact Hhold64 | lia]).
  assert (SIr : sinv sR) by (exact (sinv_restore s (ir_hold r) (ir_bits r) SI)).
  pose proof (cRest_facts c r) as (Kni & Kai & Kno & Kao & Kti & Kto & Kad & Kdt & Kob).
  assert (Gw : match is_window_blk sR with
               | Some _ => arr_len (is_window sR) = 2 ^ is_wbits sR /\ (is_wsize sR = 0 \/ is_wsize sR = 2 ^ is_wbits sR)
               | None => arr_len (is_window sR) = 0 /\ is_wsize sR = 0
               end).
  { rewrite Qwblk, Qwin, Qwbits, Qwsize.
    destruct (is_window_blk s) as [b|].
    - assert (Hn : WN <> 0) by (intros X; pose proof (proj1 WNiff X) as Y; discriminate Y).
      destruct WP as [P|P]; [exfalso; exact (Hn P)|]. rewrite WL. split; [exact P | rewrite <- P; exact Wsz].
    - assert (E0 : WN = 0) by (apply (proj2 WNiff); reflexivity). rewrite WL, E0. split; [reflexivity|].
      rewrite E0 in Wsz. destruct Wsz as [X|X]; exact X. }
  pose proof (fin_facts sR (wrap64 (is_total sR + lv_out r)) (lv_ck c r sR))
    as (Fhold & Fbits & Fwblk & Fwin & Fwbits & Fwsize).
  pose proof (mem_facts (fin_s sR (wrap64 (is_total sR + lv_out r)) (lv_ck c r sR)))
    as (Mh & Mb & Mwblk & Mwin & Mwbits & Mwsize).
  assert (Hck0 : 0 <= is_check sR < 2 ^ 64)
    by (unfold SRNGq in SRr; destruct SRr as (_ & _ & _ & _ & _ & _ & X & _); exact X).
  pose proof (lv_bytes_ok NO c r ltac:(rewrite ClNI; exact CI0) ltac:(rewrite ClNI; exact RI0)) as BY.
  assert (Hck : 0 <= lv_ck c r sR < 2 ^ 64)
    by (unfold lv_ck; destruct (lv_upd r sR); [apply UPDATE_CHECK_range; exact BY | exact Hck0]).
  assert (Had : 0 <= lv_ad c r sR < 2 ^ 64)
    by (unfold lv_ad; destruct (lv_upd r sR); [apply UPDATE_CHECK_range; exact BY | exact Cad]).
  assert (Htt : 0 <= wrap64 (is_total sR + lv_out r) < 2 ^ 64) by (apply wrap64_range).
  split.
  { split.
    { split; [apply SRNGq_mode; [apply SRNGq_fin; [exact SRr | exact Htt | exact Hck] | unfold HEAD, MEM, SYNC; lia]|].
      rewrite Mh, Mb, Mwblk, Mwin, Mwbits, Mwsize, Fhold, Fbits, Fwblk, Fwin, Fwbits, Fwsize, Qhold, Qbits.
      split; [exact (conj Rbits Rhold) | exact Gw]. }
    split; [apply sinv_mem; apply sinv_fin; exact SIr|]. split; [apply binv_saved_mem | apply cks_mem]. }
  pose proof (fin_c_facts (cRest c r) (wrap64 (ic_total_in c + wrap32 (lv_in r))) (wrap64 (ic_total_out c + lv_out r))
                (lv_ad c r sR) (dtv sR)) as CF.
  cbv zeta in CF. destruct CF as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  pose proof (dtv_range sR ltac:(rewrite Qbits; exact Rbits)) as Hdt.
  unfold zret_ok, zret_of_icall, zstrm_of_icall.
  cbn [zr_consumed zr_output zr_strm zr_rc zs_total_in zs_total_out zs_adler zs_data_type].
  rewrite E1, E3, E5, E6, E7, E8, E9, Kni, Kno, Kob. rewrite arr_slice_length.
  pose proof (wrap64_range (ic_total_in c + wrap32 (lv_in r))). pose proof (wrap64_range (ic_total_out c + lv_out r)).
  split; [repeat split; lia|]. split; [reflexivity|]. split; [lia|]. reflexivity.
Qed.

Theorem den_leave_uic : forall NI NO WN TOT0 s c r,
  0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  LRNGq NI NO WN TOT0 (mkW s c r) -> sinv s -> bcnt (mkW s c r) -> cks s ->
  UIc (fst (den_leave (mkW s c r))).
Proof.
  intros NI NO WN TOT0 s c r HNI HNO LR SI BI CK. unfold bcnt in BI. cbn [w_r] in BI. destruct BI as [B39 _].
  pose proof LR as LR0. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
  pose proof SR as SR0. unfold SRNGq in SR.
  destruct SR as (Smode & Slast & Swrap & Shd & Sflags & Sdmax & Scheck & Stotal & Swbits & Swsize & Swhave & Swnext
                  & Shold & Sbits & _).
  apply wbh_in in Swbits. destruct Swbits as [Swbits Swb23].
  pose proof CI as CI0. unfold CINV in CI.
  destruct CI as (ClNI & ClNO & Cni & Cai & Cnai & Cno & Cao & Cnao & Cinb & Coutb & Cti & Cto & Cad & Cdt).
  pose proof RI as RI0. unfold RINV in RI.
  destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & Rbits & Rhold).
  unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
  assert (Hhold64 : 0 <= ir_hold r < 2 ^ 64).
  { split; [lia|]. eapply Z.lt_le_trans; [apply (proj2 Rhold)|]. apply Z.pow_le_mono_r; lia. }
  assert (Hout : 0 <= lv_out r < 2 ^ 32) by (unfold lv_out; lia).
  rewrite (den_leave_eq s c r Hout). cbv zeta. cbn [fst].
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  pose proof (hb_facts s (ir_hold r) (ir_bits r))
    as (Qhold & Qbits & Qwblk & Qwin & Qwbits & Qwsize & Qwhave & Qwnext & Qcore & Qcheck).
  fold sR in Qhold, Qbits, Qwblk, Qwin, Qwbits, Qwsize, Qwhave, Qwnext, Qcore, Qcheck.
  assert (SRr : SRNGq sR) by (apply SRNGq_restore; [exact SR0 | exact Hhold64 | lia]).
  assert (SIr : sinv sR) by (exact (sinv_restore s (ir_hold r) (ir_bits r) SI)).
  assert (Gw : match is_window_blk sR with
               | Some _ => arr_len (is_window sR) = 2 ^ is_wbits sR /\ (is_wsize sR = 0 \/ is_wsize sR = 2 ^ is_wbits sR)
               | None => arr_len (is_window sR) = 0 /\ is_wsize sR = 0
               end).
  { rewrite Qwblk, Qwin, Qwbits, Qwsize.
    destruct (is_window_blk s) as [b|].
    - assert (Hn : WN <> 0) by (intros X; pose proof (proj1 WNiff X) as Y; discriminate Y).
      destruct WP as [P|P]; [exfalso; exact (Hn P)|]. rewrite WL. split; [exact P | rewrite <- P; exact Wsz].
    - assert (E0 : WN = 0) by (apply (proj2 WNiff); reflexivity). rewrite WL, E0. split; [reflexivity|].
      rewrite E0 in Wsz. destruct Wsz as [X|X]; exact X. }
  pose proof (fin_facts sR (wrap64 (is_total sR + lv_out r)) (lv_ck c r sR))
    as (Fhold & Fbits & Fwblk & Fwin & Fwbits & Fwsize).
  pose proof (mem_facts (fin_s sR (wrap64 (is_total sR + lv_out r)) (lv_ck c r sR)))
    as (Mh & Mb & Mwblk & Mwin & Mwbits & Mwsize).
  assert (Hck0 : 0 <= is_check sR < 2 ^ 64)
    by (unfold SRNGq in SRr; destruct SRr as (_ & _ & _ & _ & _ & _ & X & _); exact X).
  pose proof (lv_bytes_ok NO c r ltac:(rewrite ClNI; exact CI0) ltac:(rewrite ClNI; exact RI0)) as BY.
  assert (Hck : 0 <= lv_ck c r sR < 2 ^ 64)
    by (unfold lv_ck; destruct (lv_upd r sR); [apply UPDATE_CHECK_range; exact BY | exact Hck0]).
  assert (Htt : 0 <= wrap64 (is_total sR + lv_out r) < 2 ^ 64) by (apply wrap64_range).
  split.
  { split; [apply SRNGq_mode; [apply SRNGq_fin; [exact SRr | exact Htt | exact Hck] | unfold HEAD, MEM, SYNC; lia]|].
    rewrite Mh, Mb, Mwblk, Mwin, Mwbits, Mwsize, Fhold, Fbits, Fwblk, Fwin, Fwbits, Fwsize, Qhold, Qbits.
    split; [exact (conj Rbits Rhold) | exact Gw]. }
  split; [apply sinv_mem; apply sinv_fin; exact SIr|].
  split; [rewrite Mb, Fbits, Qbits; exact B39 | apply cks_mem].
Qed.

(* ------------------------------------------------------------------------- *)
(* D1: UI and IPOST (InflateCall.inflate_p_post)                              *)
(* ------------------------------------------------------------------------- *)

Theorem inflate_den_post : forall iv s zc flush,
  UI s -> zcall_ok zc -> WCL s ->
  UI (fst (inflate_den iv s zc flush)) /\ IPOST zc (snd (inflate_den iv s zc flush)).
Proof.
  intros iv s zc flush U ZC WC.
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_den. rewrite Hc. cbn [fst snd]. split; [exact U|].
    destruct ZC as (_ & _ & _ & Zti & Zto & Zad & Zdt). unfold IPOST, zret_ok, IRCS. cbn.
    rewrite arr_slice_length. pose proof (zlength_nonneg (zc_input zc)).
    split; [repeat split; lia|]. split; [lia|]. split; [lia|]. split; [cbn; tauto|].
    split; [left; right; right; reflexivity|].
    intros X; discriminate X.
  - rewrite (inflate_den_W1M iv s zc flush Hc).
    pose proof (ui_entry s zc U ZC WC) as PI.
    pose proof (inf_loop_exit iv flush _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI) as X.
    pose proof (inf_loop_rc iv flush _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI
                  ltac:(left; reflexivity)) as RC.
    cbv zeta in X, RC. destruct (inf_loop iv flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']].
    cbn [fst snd w_s w_c w_r] in X, RC |- *.
    destruct X as (LR & SI & BI & CK & EQ).
    pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (_ & CI & RI & _ & CR). unfold CROSS in CR.
    destruct CI as (ClNI & ClNO & Cni & Cai & Cnai & Cno & Cao & Cnao & _).
    destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & _).
    destruct stop as [|rc].
    + pose proof (den_leave_ui _ _ _ _ s' c' r' HNI HNO (conj LR (conj SI (conj BI CK)))) as L. cbv zeta in L.
      destruct (den_leave (mkW s' c' r')) as [s2 z]. cbn [fst snd] in L |- *.
      destruct L as (U2 & ZR & C1 & O1 & RCZ). split; [exact U2|].
      unfold IPOST. split; [exact ZR|]. rewrite C1, O1. split; [lia|]. split; [lia|].
      rewrite RCZ. split; [cbn; tauto|]. split; [left; right; left; reflexivity|]. intros X; discriminate X.
    + cbn [fst snd w_s w_c w_r]. destruct (EQ rc eq_refl) as [Eh Eb].
      destruct (ret_ui _ _ _ _ (mkW s' c' r') rc (conj LR (conj SI (conj BI CK))) Eh Eb) as [U2 ZR].
      cbn [w_s w_c] in U2, ZR.
      split; [exact U2|]. split; [exact ZR|].
      unfold zret_of_icall. cbn [zr_consumed zr_output zr_rc]. rewrite arr_slice_length.
      split; [lia|]. split; [lia|]. split; [apply RR_in; exact RC|]. split; [left; exact RC|].
      intros R0. exfalso. destruct RC as [E|[E|E]]; rewrite E in R0; discriminate R0.
Qed.

(* ------------------------------------------------------------------------- *)
(* D3: UIc (InfcCall.postc)                                                   *)
(* ------------------------------------------------------------------------- *)

Theorem inflate_den_uic : forall iv s zc flush,
  UIc s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> WCL s -> UIc (fst (inflate_den iv s zc flush)).
Proof.
  intros iv s zc flush U ZC N4 WC.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_den. rewrite Hc. cbn [fst]. exact U.
  - rewrite (inflate_den_W1M iv s zc flush Hc).
    pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
    assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
    pose proof (InfcCall.entryc s zc U ZC N4 WC) as PI.
    pose proof (InfcLoop.inf_loop_exit iv flush _ _ _ _ HNI4 HNO _ PI) as X.
    (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in); the leave reads it exactly,
       a return reads the state part only *)
    destruct (InflatePad.inf_loop_pad_ex iv flush (W1M s (icall_of_zcall zc))) as (tq & EQ0 & Etq).
    rewrite EQ0 in X. cbv zeta in X. cbn [fst snd] in X.
    destruct (inf_loop iv flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']]. cbn [fst snd] in X, Etq |- *.
    rewrite InflatePad.tin_set_eq in X. cbn [w_c] in Etq.
    destruct stop as [|rc]; [rewrite (Etq ltac:(discriminate)), InflatePad.icset_total_in_id in X|].
    all: rewrite wpad_eq in X; cbn [w_s w_c w_r] in X.
    all: destruct X as (LR & SI & BI & CK & EQ).
    + assert (Ho : 0 <= lv_out (padr r') < 2 ^ 32).
      { pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (_ & _ & RI & _ & _). unfold RINV in RI.
        destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & Rbits & Rhold). unfold lv_out. lia. }
      rewrite <- (den_state_pad s' c' r' Ho).
      exact (den_leave_uic _ _ _ _ s' (padc c') (padr r') HNI4 HNO LR SI BI CK).
    + cbn [fst w_s]. destruct (EQ rc eq_refl) as [Eh Eb].
      split; [exact (UR_of_exit _ _ _ _ s' _ (padr r') LR Eh Eb)|]. split; [exact SI|]. split; [| exact CK].
      unfold bcnt in BI. cbn [w_r] in BI. rewrite Eb. exact (proj1 BI).
Qed.

(* ------------------------------------------------------------------------- *)
(* D4: the result (InflateResultR.infl_result_ok_uic)                         *)
(* ------------------------------------------------------------------------- *)

Theorem infl_result_den_uic : forall iv s zc fl,
  UIc (iset_head s 0) -> WCL s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  let rM := snd (inflate_den iv s zc fl) in
  0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
  /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
  /\ Forall (fun b => 0 <= b < 256) (zr_output rM)
  /\ (zs_msg (zr_strm rM) = zs_msg (zc_strm zc) \/ 10 <= zs_msg (zr_strm rM) <= 27).
Proof.
  intros iv s zc fl U WC ZC N4. cbv zeta.
  replace (snd (inflate_den iv s zc fl)) with (snd (inflate_den iv (iset_head s 0) zc fl))
    by (rewrite inflate_den_head; reflexivity).
  set (t := iset_head s 0) in *. assert (UT : UIc t) by exact U. assert (WT : WCL t) by exact WC.
  clearbody t. clear U WC s.
  pose proof ZC as (Bin & Lin & Bao & Bti & Bto & Bad & Bdt).
  destruct (inflateStateCheck t) eqn:Hc.
  { unfold inflate_den. rewrite Hc. unfold zret_of_icall, zstrm_of_icall, icall_of_zcall.
    cbn [fst snd zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler
         ic_data_type ic_msg].
    split; [exact Bti|]. split; [exact Bto|]. split; [exact Bad|]. split; [exact Bdt|].
    split; [unfold Z_STREAM_ERROR; lia|]. split; [| left; reflexivity].
    apply (slice_bytes _ 0); [intros i Hi; lia | lia | lia | lia]. }
  rewrite (inflate_den_W1M iv t zc fl Hc).
  set (c0 := icall_of_zcall zc).
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
  pose proof (InfcCall.entryc t zc UT ZC N4 WT) as PI. fold c0 in PI.
  assert (HB : RB (wpad (W1M t c0))) by (left; reflexivity).
  pose proof (InfcLoop.inf_loop_exit iv fl _ _ _ _ HNI4 HNO _ PI) as X.
  pose proof (InfcLoop.inf_loop_rcc iv fl _ _ _ _ HNI4 HNO _ PI HB) as RC.
  assert (M0 : InflateResultOk.mok (zs_msg (zc_strm zc)) (w_c (W1M t c0))) by (left; reflexivity).
  pose proof (InflateResultOk.inf_loop_msg (zs_msg (zc_strm zc)) iv fl (W1M t c0) M0) as MS.
  unfold InflateResultOk.mok in MS.
  (* [14]                            InflatePad.inf_loop_pad_ex (zlib 1.4 DICT total_in): the padded exit record is
     the plain one but for total_in, whose range InflateTin.inf_loop_tin_range gives (Ttin) *)
  destruct (InflatePad.inf_loop_pad_ex iv fl (W1M t c0)) as (tq & EQ0 & _).
  pose proof (InflateTin.inf_loop_tin_range iv fl (W1M t c0) Bti) as Ttin.
  rewrite EQ0 in X, RC. cbv zeta in X, RC. cbn [fst snd] in X, RC.
  destruct (inf_loop iv fl (W1M t c0)) as [stop [s' c' r']]. cbn [snd w_c] in X, RC, MS. cbn [snd] in Ttin.
  rewrite InflatePad.tin_set_eq, InflatePad.wpad_eq in X, RC. cbn [w_s w_c w_r] in X, RC.
  destruct X as (LR & _ & _ & _ & _). apply LRNGq_iff in LR. destruct LR as (_ & CI & RI & _ & _).
  unfold CINV, InflatePad.padc in CI.
  cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type
       ic_msg icset_next_in icset_input icset_total_in] in CI.
  destruct CI as (_ & ClNO & _ & _ & _ & Cno & Cao & Cnao & _ & Coutb & Cti & Cto & Cad & Cdt).
  unfold RINV, InflatePad.padr in RI.
  cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_in irset_next] in RI.
  destruct RI as (_ & _ & _ & Rpt & Rlf & Rpl & _ & Rout & Rol & Rbits & _).
  destruct stop as [|rc].
  - (* the denied leave: the restored call's totals, adler and data_type, Z_MEM_ERROR *)
    assert (Hout : 0 <= lv_out r' < 2 ^ 32) by (unfold lv_out; lia).
    rewrite (den_leave_eq s' c' r' Hout). cbv zeta. cbn [snd].
    set (sR := iset_bits (iset_hold s' (ir_hold r')) (ir_bits r')).
    assert (HbR : is_bits sR = ir_bits r') by reflexivity.
    pose proof (cRest_facts c' r') as (Kni & Kai & Kno & Kao & Kti & Kto & Kad & Kdt & Kob).
    pose proof (fin_c_facts (cRest c' r') (wrap64 (ic_total_in c' + wrap32 (lv_in r'))) (wrap64 (ic_total_out c' + lv_out r'))
                  (lv_ad c' r' sR) (dtv sR)) as CF.
    cbv zeta in CF. destruct CF as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
    assert (BY1 : Forall (fun b => 0 <= b < 256) (arr_slice (ic_outbuf c') 0 (ir_put r')))
      by (apply (slice_bytes _ (zc_avail_out zc)); [exact Coutb | lia | lia | lia]).
    assert (BY2 : Forall (fun b => 0 <= b < 256) (lv_bytes c' r'))
      by (unfold lv_bytes, lv_out; apply (slice_bytes _ (zc_avail_out zc)); [exact Coutb | lia | lia | lia]).
    unfold zret_of_icall, zstrm_of_icall.
    cbn [zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg].
    rewrite E5, E6, E7, E8, E9, E3, E10, Kno, Kob.
    split; [apply wrap64_range|]. split; [apply wrap64_range|].
    split; [unfold lv_ad; destruct (lv_upd r' sR); [apply UPDATE_CHECK_range; exact BY2 | exact Cad]|].
    split; [apply dtv_range; rewrite HbR; exact Rbits|].
    split; [unfold Z_MEM_ERROR; lia|]. split; [exact BY1|].
    change (ic_msg (cRest c' r')) with (ic_msg c'). exact MS.
  - (* a return: the loop's call record *)
    unfold zret_of_icall, zstrm_of_icall.
    cbn [fst snd zr_strm zr_rc zr_output zs_total_in zs_total_out zs_adler zs_data_type zs_msg w_c].
    split; [exact Ttin|]. split; [exact Cto|]. split; [exact Cad|]. split; [exact Cdt|].
    split; [destruct RC as [E|[E|E]]; rewrite E; unfold Z_NEED_DICT, Z_MEM_ERROR, Z_STREAM_ERROR; lia|].
    split; [apply (slice_bytes _ (zc_avail_out zc)); [exact Coutb | lia | lia | lia]|].
    exact MS.
Qed.

(* ------------------------------------------------------------------------- *)
(* D5: wrap and not SYNC (InflatePostR.inflate_p_wn)                          *)
(* ------------------------------------------------------------------------- *)

Theorem inflate_den_wn : forall iv s zc flush, is_mode s <> SYNC ->
  let s' := fst (inflate_den iv s zc flush) in is_wrap s' = is_wrap s /\ is_mode s' <> SYNC.
Proof.
  intros iv s zc flush Hm. cbv zeta. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_den. rewrite Hc. cbn [fst]. split; [reflexivity| exact Hm].
  - rewrite (inflate_den_entry iv s zc flush Hc).
    assert (E0 : InflatePostR.WNS (is_wrap s) (w_s (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)))).
    { unfold InflatePostR.WNS. rewrite wentry_s. unfold InflatePHead.sent.
      destruct (is_mode s =? TYPE).
      - rewrite is_wrap_set_mode, is_mode_set. split; [reflexivity | unfold TYPEDO, SYNC; lia].
      - split; [reflexivity | exact Hm]. }
    pose proof (InflatePostR.inf_loop_wn iv flush (is_wrap s) _ E0) as X.
    destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
    + destruct X as [Xw _]. pose proof (den_state_facts s' c' r') as (Dw & _ & _ & _ & _ & _ & _ & Dm & _).
      cbv zeta in Dw, Dm. rewrite Dw, Dm. split; [exact Xw | unfold MEM, SYNC; lia].
    + exact X.
Qed.

(* ------------------------------------------------------------------------- *)
(* D6: the window's length (InflateWinLenR.inflate_p_wl_none)                 *)
(* ------------------------------------------------------------------------- *)

Theorem inflate_den_wl : forall iv s zc flush,
  arr_len (is_window (fst (inflate_den iv s zc flush))) = arr_len (is_window s).
Proof.
  intros iv s zc flush. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_den. rewrite Hc. reflexivity.
  - rewrite (inflate_den_entry iv s zc flush Hc).
    assert (E0 : InflateWinLenR.WLS (arr_len (is_window s))
                   (w_s (InflatePHead.wentry (InflatePHead.sent s) (icall_of_zcall zc)))).
    { unfold InflateWinLenR.WLS. rewrite wentry_s. unfold InflatePHead.sent.
      destruct (is_mode s =? TYPE); [rewrite is_window_set_mode|]; reflexivity. }
    pose proof (InflateWinLenR.inf_loop_wl iv flush (arr_len (is_window s)) _ E0) as X.
    destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
    + unfold InflateWinLenR.WLS in X. pose proof (den_state_facts s' c' r') as (_ & _ & Dwin & _). cbv zeta in Dwin.
      rewrite Dwin. exact X.
    + exact X.
Qed.

(* ------------------------------------------------------------------------- *)
(* D2: gzio's zri model part (InflateSmodR.smod_inflate_ref), when the call   *)
(* asked for a window                                                          *)
(* ------------------------------------------------------------------------- *)

Theorem smod_inflate_den : forall s zc flush,
  UI s -> WCL s -> is_bits s <= 39 -> InflateCarDef.LXSw s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
  snd (inflate_p ivar_ref None s zc flush) <> None ->
  let s' := fst (inflate_den ivar_ref s zc flush) in
  UI s' /\ WCL s' /\ is_bits s' <= 39 /\ InflateCarDef.LXSw s'.
Proof.
  intros s zc flush U W B X ZC N4 ASK. cbv zeta.
  assert (UC : UIc s) by (destruct U as (U1 & U2 & _ & U4); exact (conj U1 (conj U2 (conj B U4)))).
  pose proof (inflate_den_post ivar_ref s zc flush U ZC W) as [U' _].
  pose proof (inflate_den_uic ivar_ref s zc flush UC ZC N4 W) as (_ & _ & B' & _).
  split; [exact U'|]. revert B'.
  destruct (inflateStateCheck s) eqn:Hc.
  { exfalso. apply ASK. unfold inflate_p. rewrite Hc. reflexivity. }
  rewrite (InflateCall.inflate_p_W1M ivar_ref None s zc flush Hc) in ASK.
  rewrite (inflate_den_W1M ivar_ref s zc flush Hc).
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  pose proof (ui_entry s zc U ZC W) as PI.
  pose proof (inf_loop_exit ivar_ref flush _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI) as XX.
  pose proof (inf_loop_exit_wcl ivar_ref flush _ _ (arr_len (is_window s)) (zs_total_out (zc_strm zc)) HNI HNO _ PI)
    as XW.
  assert (L0 : InflateLxsFrame.LXN (w_s (W1M s (icall_of_zcall zc)))).
  { unfold W1M, s_entryM. cbn [w_s].
    exact (InflateLxsFrame.lxn_sent s (proj1 (proj1 (InflateCarInflate.lxsw_split s) X))). }
  pose proof (InflateLxsFrameR.inf_loop_lxn_ref ivar_ref flush _ eq_refl L0) as XL.
  cbv zeta in XX. revert ASK.
  destruct (inf_loop ivar_ref flush (W1M s (icall_of_zcall zc))) as [stop [s' c' r']].
  cbn [fst snd w_s w_c w_r] in XX, XW, XL |- *.
  intros ASK B'.
  destruct stop as [|rc]; [| exfalso; apply ASK; reflexivity].
  (* the asked leave: leave_need, no window *)
  destruct XX as (LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _).
  unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
  unfold inf_leave_p in ASK. rewrite RESTORE_eq in ASK. cbn [w_s w_c w_r] in ASK. cbv zeta in ASK.
  pose proof (hb_facts s' (ir_hold r') (ir_bits r'))
    as (Qhold & Qbits & Qwblk & Qwin & Qwbits & Qwsize & Qwhave & Qwnext & Qcore & Qcheck).
  cbv zeta in Qhold, Qbits, Qwblk, Qwin, Qwbits, Qwsize, Qwhave, Qwnext, Qcore, Qcheck.
  revert ASK. rewrite Qwblk.
  destruct (is_window_blk s') eqn:WB.
  { destruct (leave_need _ _ _ _); intros ASK; exfalso; apply ASK; reflexivity. }
  destruct (leave_need flush (iset_bits (iset_hold s' (ir_hold r')) (ir_bits r')) (cRest c' r') r') eqn:LN;
    [| intros ASK; exfalso; apply ASK; reflexivity].
  intros _.
  assert (WN0 : arr_len (is_window s) = 0) by (apply (proj2 WNiff); reflexivity).
  assert (WS0 : is_wsize s' = 0) by (rewrite WN0 in Wsz; destruct Wsz as [Y|Y]; exact Y).
  pose proof (cRest_facts c' r') as (_ & _ & _ & Kao & _).
  assert (LN' : ir_out r' <> ir_left r' /\ is_mode s' < BAD).
  { unfold leave_need in LN. rewrite Qwsize, WS0, Kao in LN.
    change (is_mode (iset_bits (iset_hold s' (ir_hold r')) (ir_bits r'))) with (is_mode s') in LN.
    cbn [Z.eqb negb orb] in LN. apply andb_true_iff in LN. destruct LN as [LN _]. apply andb_true_iff in LN.
    destruct LN as [LN1 LN2]. apply negb_true_iff, Z.eqb_neq in LN1. apply Z.ltb_lt in LN2. exact (conj LN1 LN2). }
  destruct LN' as [OUT MB].
  destruct XW as [WCs D]. cbn [w_s w_r] in WCs, D.
  assert (NH : is_mode s' <> HEAD) by (intros E; apply OUT; apply D; rewrite E; unfold HEAD, DICT; lia).
  pose proof (den_state_facts s' c' r') as (Dw & Dwb & Dwin & Dwblk & Dws & Dfl & Dhd & Dm & Dbits). cbv zeta in *.
  split; [| split; [exact B'|]].
  - (* WCL *) intros H0. rewrite Dwb in H0. destruct (WCs H0) as (A & _ & C).
    split; [rewrite Dw; exact A|]. split; [right; rewrite Dm; unfold BAD, MEM; lia | rewrite Dwblk; exact C].
  - (* LXSw = LXN /\ BKm, at mode MEM *)
    apply (proj2 (InflateCarInflate.lxsw_split _)). split.
    + unfold InflateLxsFrame.LXN in *. rewrite Dw, Dwb, Dfl, Dhd, Dm.
      destruct XL as (L1 & L2 & L3 & L4 & L5).
      split; [exact L1|]. split.
      { destruct L2 as [(Z0 & M0)|Wr]; [| right; exact Wr]. exfalso.
        destruct M0 as [M0|[M0|M0]]; [exact (NH M0) | rewrite M0 in MB | rewrite M0 in MB];
          unfold BAD, SYNC in MB; lia. }
      split.
      { destruct L3 as [F0|[(F1 & M0)|[F2|F3]]]; [left; exact F0 | | right; right; left; exact F2
                                                 | right; right; right; exact F3].
        exfalso. destruct M0 as [M0|[M0|M0]]; [exact (NH M0) | rewrite M0 in MB | rewrite M0 in MB];
          unfold BAD, SYNC in MB; lia. }
      split; [exact L4|]. intros E. exfalso. unfold MEM, FLAGS in E. lia.
    + unfold InflateCarDef.BKm. rewrite Dm. split; intros E; exfalso; unfold MEM, LENEXT, DIST in E; lia.
Qed.
