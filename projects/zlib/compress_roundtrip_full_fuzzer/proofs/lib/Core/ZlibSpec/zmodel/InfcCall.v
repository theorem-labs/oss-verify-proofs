(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, the DICT total_in ripple,           s3): rt14 REPLACE; zlib 1.4's
   DICT arm writes total_in before it returns Z_NEED_DICT (InflateTin.tinR, InflatePad.inf_loop_pad_ex).  Edits marked [14]. *)
(*         (E9p,           ): the call-level model facts over InflateInvC. ENTRYc (pinvc of the padded entry record),
   the leave over the padded exit facts (InflateLeave.leave_p_ui with binv_saved -> bits <= 39), and POSTc (inflate_p
   keeps UIc), in the words of       's J6U/InflCallC.entryc_stmt / postc_stmt. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateGarbBase ubsan_halts.ZlibSpec.zmodel.InflateGarbFast
  Core.ZlibSpec.zmodel.InflateGarb ubsan_halts.ZlibSpec.zmodel.ModelRel ubsan_halts.ZlibSpec.zmodel.FillWinModel
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvRun ubsan_halts.ZlibSpec.zmodel.InflateInvTab
  Core.ZlibSpec.zmodel.InflateInvKit Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall
  Core.ZlibSpec.zmodel.InflateIeqApi ubsan_halts.ZlibSpec.zmodel.HarnessKit ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflateLeave Core.ZlibSpec.zmodel.InflateRc Core.ZlibSpec.zmodel.InflateCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateInvC
  ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflatePad Core.ZlibSpec.zmodel.InfcLoop.
Import ListNotations.
Local Open Scope Z_scope.

Unset Lia Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* ------------------------------------------------------------------ *)
(** *** ENTRYc                                                         *)
(* ------------------------------------------------------------------ *)
Lemma arr_get_of_list_neg : forall l j, j < 0 -> arr_get (arr_of_list l) j = 0.
Proof.
  intros l j Hj. unfold arr_of_list, parr_of_list. rewrite (arr_get_upd _ _ _ _ 0).
  replace (0 <=? j) with false by (symmetry; apply Z.leb_gt; lia). cbn [andb]. apply arr_get_make.
Qed.

Theorem entryc : forall s zc, UIc s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> WCL s ->
  pinvc (zlength (zc_input zc) + 4) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc))
        (wpad (W1M s (icall_of_zcall zc))).
Proof.
  intros s zc (R & SI & B39 & CK) ZC N4 WC.
  pose proof (LRNGq_entry s zc R ZC) as LR.
  pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
  pose proof (s_entryM_fields s) as (Eh & Eb & _).
  unfold W1M in *. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
  unfold CINV in CI. unfold RINV in RI. unfold CROSS in CR.
  unfold icall_of_zcall in *.
  cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in CI, RI, CR.
  destruct CI as (ClNI & ClNO & Cni & Cai & Cnai & Cno & Cao & Cnao & Cinb & Coutb & Cti & Cto & Cad & Cdt).
  destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & Rbits & Rhold).
  unfold pinvc, wpad. cbn [w_s w_c w_r].
  split; [lia|].
  split; [apply LRNGq_mk; [exact SR | | | exact WI | ] |].
  - unfold CINV.
    cbn [ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type
         icset_next_in icset_input].
    split; [unfold arr_pad4; rewrite arr_len_init; lia|]. split; [exact ClNO|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [| split; [exact Coutb | split; [exact Cti | split; [exact Cto | split; [exact Cad | exact Cdt]]]]].
    intros i Hi. rewrite arr_get_pad4. destruct (Z_lt_le_dec (i - 4) 0) as [Hn|Hp].
    + rewrite arr_get_of_list_neg by exact Hn. lia.
    + apply Cinb. lia.
  - unfold RINV. cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_in irset_next
                      ic_next_in ic_avail_in ic_next_out ic_avail_out].
    repeat split; lia.
  - unfold CROSS. cbn [ic_total_out icset_next_in icset_input ir_out ir_left ir_put irset_in irset_next
                       ic_next_in ic_avail_in ic_next_out ic_avail_out]. exact CR.
  - split; [apply sinv_entry; exact SI|]. split; [| split; [| split]].
    + unfold xinv. cbn [w_s w_c w_r ir_ret ir_put ir_out ir_left ic_next_out irset_in irset_next icset_next_in icset_input].
      split; [left; reflexivity|]. split; [lia|]. left. lia.
    + unfold bcnt. cbn [w_r ir_bits ir_next irset_in irset_next ic_next_in]. rewrite Eb. lia.
    + unfold cinv. cbn [w_s w_c w_r ir_put ir_out ir_left ir_have ir_hold ir_bits ic_next_out ic_avail_in ic_avail_out
                        irset_in irset_next icset_next_in icset_input].
      split; [apply cks_entry; exact CK|]. split; [intros _; reflexivity|]. split; [intros _; repeat split; reflexivity|].
      split; [intros X; exfalso; exact (X eq_refl)|]. split; lia.
    + apply wcl_entry. exact WC.
Qed.

(* ------------------------------------------------------------------ *)
(** *** the leave: its state part does not read the input             *)
(* ------------------------------------------------------------------ *)
Lemma leave_tail_fst : forall flush s c r, fst (leave_tail flush s c r) =
  (let out := wrap32 (ir_out r - ic_avail_out c) in
   let s := iset_total s (wrap64 (is_total s + out)) in
   if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0)
   then iset_check s (UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out))
   else s).
Proof. intros flush s c r. unfold leave_tail. cbv zeta. destruct (_ && _); reflexivity. Qed.

Lemma leave_state_pad : forall ans flush w,
  fst (fst (inf_leave_p ans flush (wpad w))) = fst (fst (inf_leave_p ans flush w)).
Proof.
  intros ans flush [s c r]. unfold inf_leave_p, leave_need. rewrite wpad_eq. cbn [w_s w_c w_r]. rewrite !RESTORE_eq.
  unfold padc, padr, cRest.
  cbn [w_s w_c w_r ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret irset_in irset_next
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out icset_next_in icset_input icset_avail_in
       icset_avail_out icset_next_out].
  destruct (_ || _); [destruct (is_window_blk _); [| destruct ans as [[b g]|]] |]; cbn [fst snd]; rewrite ?leave_tail_fst;
    cbn [ir_out ic_avail_out ic_outbuf ic_next_out]; reflexivity.
Qed.

(** InflateLeave.leave_p_ui over the exit facts of pinvc: binv_saved goes, bits <= 39 (bcnt) takes its place *)
Theorem leave_p_uic : forall ans flush NI NO WN TOT0 s c r,
  0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 ->
  LRNGq NI NO WN TOT0 (mkW s c r) -> sinv s -> bcnt (mkW s c r) -> cks s ->
  let '(p, asked) := inf_leave_p ans flush (mkW s c r) in
  UIc (fst p) /\ zret_ok (snd p) /\ LVPOST flush c r (snd p).
Proof.
  intros ans flush NI NO WN TOT0 s c r HNI HNO LR SI BI CK. unfold bcnt in BI. cbn [w_r] in BI. destruct BI as [B39 _].
  pose proof LR as LR0. apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & CR).
  pose proof SR as SR0. unfold SRNGq in SR.
  destruct SR as (Smode & Slast & Swrap & Shd & Sflags & Sdmax & Scheck & Stotal & Swbits & Swsize & Swhave & Swnext & Shold & Sbits & _).
  apply wbh_in in Swbits. destruct Swbits as [Swbits Swb23].
  pose proof CI as CI0. unfold CINV in CI. destruct CI as (ClNI & ClNO & Cni & Cai & Cnai & Cno & Cao & Cnao & Cinb & Coutb & Cti & Cto & Cad & Cdt).
  pose proof RI as RI0. unfold RINV in RI. destruct RI as (Rnx & Rhv & Rnh & Rpt & Rlf & Rpl & Rin & Rout & Rol & Rbits & Rhold).
  unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
  assert (Hhold64 : 0 <= ir_hold r < 2 ^ 64).
  { split; [lia|]. eapply Z.lt_le_trans; [apply (proj2 Rhold)|]. apply Z.pow_le_mono_r; lia. }
  assert (Hout : 0 <= lv_out r < 2 ^ 32) by (unfold lv_out; lia). assert (Hin : 0 <= lv_in r < 2 ^ 32) by (unfold lv_in; lia).
  unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r].
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)).
  pose proof (hb_facts s (ir_hold r) (ir_bits r)) as (Qhold & Qbits & Qwblk & Qwin & Qwbits & Qwsize & Qwhave & Qwnext & Qcore & Qcheck).
  fold sR in Qhold, Qbits, Qwblk, Qwin, Qwbits, Qwsize, Qwhave, Qwnext, Qcore, Qcheck.
  assert (SRr : SRNGq sR) by (apply SRNGq_restore; [exact SR0 | exact Hhold64 | lia]).
  assert (SIr : sinv sR) by (exact (sinv_restore s (ir_hold r) (ir_bits r) SI)).
  assert (CKr : cks sR) by (exact (cks_restore s (ir_hold r) (ir_bits r) CK)).
  pose proof (cRest_facts c r) as (Kni & Kai & Kno & Kao & Kti & Kto & Kad & Kdt & Kob).
  (* [comment removed for export] *)
  set (GOOD := fun s0 : inflate_state =>
         SRNGq s0 /\ sinv s0 /\ cks s0
         /\ is_hold s0 = ir_hold r /\ is_bits s0 = ir_bits r
         /\ match is_window_blk s0 with
            | Some _ => arr_len (is_window s0) = 2 ^ is_wbits s0 /\ (is_wsize s0 = 0 \/ is_wsize s0 = 2 ^ is_wbits s0)
            | None => arr_len (is_window s0) = 0 /\ is_wsize s0 = 0
            end).
  assert (GR : GOOD sR).
  { subst GOOD. cbv beta. split; [exact SRr|]. split; [exact SIr|]. split; [exact CKr|].
    split; [exact Qhold|]. split; [exact Qbits|]. rewrite Qwblk, Qwin, Qwbits, Qwsize.
    destruct (is_window_blk s) as [b|].
    - assert (Hn : WN <> 0) by (intros X; pose proof (proj1 WNiff X) as Y; discriminate Y).
      destruct WP as [P|P]; [exfalso; exact (Hn P)|]. rewrite WL. split; [exact P | rewrite <- P; exact Wsz].
    - assert (E0 : WN = 0) by (apply (proj2 WNiff); reflexivity). rewrite WL, E0. split; [reflexivity|].
      rewrite E0 in Wsz. destruct Wsz as [X|X]; exact X. }
  (* [comment removed for export] *)
  assert (KONT : forall so : option inflate_state,
            match so with None => True | Some s0 => GOOD s0 end ->
            let p := match so with
                     | None => (iset_mode sR MEM, zret_of_icall (cRest c r) Z_MEM_ERROR)
                     | Some s' => leave_tail flush s' (cRest c r) r
                     end in
            UIc (fst p) /\ zret_ok (snd p) /\ LVPOST flush c r (snd p)).
  { intros [s0|] G; cbv zeta.
    - subst GOOD. cbv beta in G. destruct G as (G1 & G2 & G4 & Gh & Gb & Gw).
      rewrite (leave_tail_eq flush s0 c r Hout Hin). cbn [fst snd].
      pose proof (fin_facts s0 (wrap64 (is_total s0 + lv_out r)) (lv_ck c r s0)) as (Fhold & Fbits & Fwblk & Fwin & Fwbits & Fwsize).
      assert (Hck0 : 0 <= is_check s0 < 2 ^ 64) by (unfold SRNGq in G1; destruct G1 as (_ & _ & _ & _ & _ & _ & X & _); exact X).
      pose proof (lv_bytes_ok NO c r ltac:(rewrite ClNI; exact CI0) ltac:(rewrite ClNI; exact RI0)) as BY.
      assert (Hck : 0 <= lv_ck c r s0 < 2 ^ 64) by (unfold lv_ck; destruct (lv_upd r s0); [apply UPDATE_CHECK_range; exact BY | exact Hck0]).
      assert (Had : 0 <= lv_ad c r s0 < 2 ^ 64) by (unfold lv_ad; destruct (lv_upd r s0); [apply UPDATE_CHECK_range; exact BY | exact Cad]).
      assert (Htt : 0 <= wrap64 (is_total s0 + lv_out r) < 2 ^ 64) by (apply wrap64_range).
      split.
      + split.
        { split; [apply SRNGq_fin; [exact G1 | exact Htt | exact Hck]|].
          rewrite Fhold, Fbits, Fwblk, Fwin, Fwbits, Fwsize, Gh, Gb. split; [exact (conj Rbits Rhold) | exact Gw]. }
        split; [apply sinv_fin; exact G2|]. split; [rewrite Fbits, Gb; exact B39|]. apply cks_fin_lv. exact G4.
      + pose proof (fin_c_facts (cRest c r) (wrap64 (ic_total_in c + lv_in r)) (wrap64 (ic_total_out c + lv_out r)) (lv_ad c r s0) (dtv s0)) as CF.
        cbv zeta in CF. destruct CF as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
        pose proof (dtv_range s0 ltac:(rewrite Gb; exact Rbits)) as Hdt.
        unfold zret_ok, LVPOST, zret_of_icall, zstrm_of_icall.
        cbn [zr_consumed zr_output zr_strm zr_rc zs_total_in zs_total_out zs_adler zs_data_type].
        rewrite E1, E3, E5, E6, E7, E8, E9, Kni, Kno, Kob. rewrite arr_slice_length.
        pose proof (wrap64_range (ic_total_in c + lv_in r)). pose proof (wrap64_range (ic_total_out c + lv_out r)).
        split; [repeat split; lia|]. split; [reflexivity|]. split; [lia|]. left. repeat split; reflexivity.
    - cbn [fst snd]. pose proof (mem_facts sR) as (Mh & Mb & Mwblk & Mwin & Mwbits & Mwsize).
      split.
      + split.
        { split; [apply SRNGq_mode; [exact SRr | unfold HEAD, MEM, SYNC; lia]|].
          rewrite Mh, Mb, Mwblk, Mwin, Mwbits, Mwsize, Qhold, Qbits. split; [exact (conj Rbits Rhold)|].
          subst GOOD. cbv beta in GR. destruct GR as (_ & _ & _ & _ & _ & Gw). exact Gw. }
        split; [apply sinv_mem; exact SIr|]. split; [rewrite Mb, Qbits; exact B39 | apply cks_mem].
      + unfold zret_ok, LVPOST, zret_of_icall, zstrm_of_icall.
        cbn [zr_consumed zr_output zr_strm zr_rc zs_total_in zs_total_out zs_adler zs_data_type].
        rewrite Kni, Kno, Kob, Kti, Kto, Kad, Kdt, arr_slice_length.
        split; [repeat split; lia|]. split; [reflexivity|]. split; [lia|]. right. reflexivity. }
  pose proof (hb_facts s (ir_hold r) (ir_bits r)) as HB. cbv zeta in HB.
  replace (wrap32 (ir_out r - ic_avail_out (cRest c r))) with (lv_out r) by (rewrite Kao; symmetry; apply wrap32_id; exact Hout).
  rewrite Kob, Kno.
  destruct (leave_need flush sR (cRest c r) r).
  - (* [comment removed for export] *)
    assert (UW : forall s1, GOOD s1 -> is_window_blk s1 <> None -> GOOD (uw_core s1 (ic_outbuf c) (ir_put r) (lv_out r))).
    { intros s1 G1 Hsome. subst GOOD. cbv beta in G1 |- *. destruct G1 as (G1 & G2 & G4 & Gh & Gb & Gw).
      destruct (is_window_blk s1) as [b|] eqn:Eb; [| exfalso; exact (Hsome eq_refl)]. destruct Gw as [GL GS].
      pose proof G1 as G1'. unfold SRNGq in G1'.
      destruct G1' as (_ & _ & _ & _ & _ & _ & _ & _ & Ywbits & Ywsize & Ywhave & Ywnext & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ywinb & Ywhn & Ywnh & _).
      apply wbh_in in Ywbits. destruct Ywbits as [_ Ywb23].
      pose proof (uw_core_wfacts s1 (ic_outbuf c) (ir_put r) (lv_out r) Ywb23 GL (ltac:(destruct GS as [X|X]; [left; exact X | right; rewrite X, GL; reflexivity]))
                    Ywhave Ywnext Ywhn Ywnh Hout) as WF. cbv zeta in WF. destruct WF as (F1 & F2 & F3 & F4 & F5).
      pose proof (uw_core_bytes s1 (ic_outbuf c) (ir_put r) (lv_out r) Ywb23 GL (ltac:(destruct GS as [X|X]; [left; exact X | right; rewrite X, GL; reflexivity]))
                    Ywhave Ywnext Ywhn Hout Ywinb ltac:(intros i Hi; apply Coutb; unfold lv_out in *; lia)) as WB.
      destruct (uw_core_shape s1 (ic_outbuf c) (ir_put r) (lv_out r)) as (ws & wh & wn & w & EQ).
      rewrite EQ in F1, F2, F3, F4, F5, WB |- *.
      pose proof (wset_facts s1 ws wh wn w) as X. cbv zeta in X.
      destruct X as (Xws & Xwh & Xwn & Xw & Xcore & Xhold & Xbits & Xcheck & Xwblk & Xwbits).
      rewrite Xws in F1. rewrite Xwn in F2, F4. rewrite Xwh in F3, F4. rewrite Xw in F5, WB.
      assert (HWNb : 1 <= arr_len (is_window s1) <= 8388608).
      { rewrite GL. split; [change 1 with (2 ^ 0) | change 8388608 with (2 ^ 23)]; apply Z.pow_le_mono_r; lia. }
      split.
      { apply SRNGq_wset; [exact G1 | lia | lia | lia | exact WB | intros _; lia | intros _ Hlt; apply F4; lia | intros _; rewrite F5; exact GL]. }
      split; [apply (sinv_core s1); [exact Xcore | rewrite Xwh, Xws; lia | rewrite Xwn, Xws; lia | exact G2]|].
      split; [apply (cks_core s1); [exact Xcore | exact Xcheck | exact G4]|].
      split; [rewrite Xhold; exact Gh|]. split; [rewrite Xbits; exact Gb|].
      rewrite Xwblk, Eb, Xw, Xwbits, Xws, F5, F1. split; [exact GL | right; exact GL]. }
    rewrite Qwblk. destruct (is_window_blk s) as [b|] eqn:Ewb.
    + (* [comment removed for export] *)
      exact (KONT (Some _) (UW sR GR ltac:(rewrite Qwblk; intros X; discriminate X))).
    + destruct ans as [[b g]|].
      * (* [comment removed for export] *)
        apply (KONT (Some _)). apply UW; [| cbn [uw_fresh is_window_blk iset_window iset_window_blk]; destruct sR; cbn; intros X; discriminate X].
        assert (E0 : WN = 0) by (apply (proj2 WNiff); reflexivity).
        subst GOOD. cbv beta in GR |- *. destruct GR as (G1 & G2 & G4 & Gh & Gb & Gw).
        pose proof (fresh_facts sR b g) as X. cbv zeta in X.
        destruct X as (Xwblk & Xw & Xwbits & Xws & Xwh & Xwn & Xhold & Xbits & Xcore & Xcheck).
        assert (WB : forall i, 0 <= i < arr_len (is_window (uw_fresh sR b g)) -> 0 <= arr_get (is_window (uw_fresh sR b g)) i < 256).
        { intros i _. rewrite Xw. unfold iarr_u8_of. rewrite arr_get_init. unfold init_u8. pose proof (wrap8_range (g (0 + i))). lia. }
        split; [unfold uw_fresh; apply SRNGq_wblk; [exact G1 | intros i Hi; apply WB; rewrite Xw; exact Hi
                                                | unfold iarr_u8_of; rewrite arr_len_init, shl32_wbits23 by (rewrite Qwbits; lia); reflexivity]|].
        split; [apply (sinv_core sR); [exact Xcore | rewrite Xwh, Xws, Qwhave, Qwsize; unfold sinv in SI; lia | rewrite Xwn, Xws, Qwnext, Qwsize; unfold sinv in SI; lia | exact G2]|].
        split; [apply (cks_core sR); [exact Xcore | exact Xcheck | exact G4]|].
        split; [rewrite Xhold; exact Gh|]. split; [rewrite Xbits; exact Gb|].
        rewrite Xwblk, Xw, Xwbits, Xws, Qwbits, Qwsize. unfold iarr_u8_of. rewrite arr_len_init, shl32_wbits23 by lia.
        split; [reflexivity|]. left. rewrite E0 in Wsz. destruct Wsz as [X|X]; exact X.
      * (* [comment removed for export] *) exact (KONT None Logic.I).
  - (* [comment removed for export] *)
    exact (KONT (Some sR) GR).
Qed.

(* ------------------------------------------------------------------ *)
(** *** POSTc                                                          *)
(* ------------------------------------------------------------------ *)
(** inflate_p keeps UIc: the loop runs on the padded entry record (ENTRYc, PADc), and the leave's state part is the same
    on the padded and the plain exit record *)
Theorem postc : forall (iv : ivariant) ans s zc flush,
  UIc s -> zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 -> WCL s -> UIc (fst (fst (inflate_p iv ans s zc flush))).
Proof.
  intros iv ans s zc flush U ZC N4 WC.
  destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst]. exact U.
  - rewrite (inflate_p_W1M iv ans s zc flush Hc).
    pose proof (zcall_NI zc ZC) as HNI. pose proof (zcall_NO zc ZC) as HNO.
    assert (HNI4 : 0 <= zlength (zc_input zc) + 4 < 2 ^ 32) by lia.
    pose proof (entryc s zc U ZC N4 WC) as PI.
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
    + rewrite <- (leave_state_pad ans flush (mkW s' c' r')). rewrite wpad_eq. cbn [w_s w_c w_r].
      pose proof (leave_p_uic ans flush _ _ _ _ s' (padc c') (padr r') HNI4 HNO LR SI BI CK) as L.
      destruct (inf_leave_p ans flush (mkW s' (padc c') (padr r'))) as [[s2 z] asked]. cbn [fst] in L |- *. exact (proj1 L).
    + cbn [fst w_s]. destruct (EQ rc eq_refl) as [Eh Eb].
      split; [exact (UR_of_exit _ _ _ _ s' _ (padr r') LR Eh Eb)|]. split; [exact SI|]. split; [| exact CK].
      unfold bcnt in BI. cbn [w_r] in BI. rewrite Eb. exact (proj1 BI).
Qed.
