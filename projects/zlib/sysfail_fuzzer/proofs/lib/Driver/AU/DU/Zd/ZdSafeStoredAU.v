(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz DeflateBlk SendModel AdlerModel DeflateInv DeflateInvKeep DeflInvStored
  RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvFw DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FlushPend6u. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_5. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_9. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_A. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DeflStored6u_C.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_YW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_X. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_H. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_N. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_T. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_W. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_K. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_U. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_G. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DStA6a_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FlushPendF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

 
Lemma e_fcond : forall flush X, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FCONDA flush X = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FCOND flush X.
Proof. reflexivity. Qed.
#[local] Strategy opaque [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_stored_block].
Lemma e_ftsb : forall flush X, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FTSBA flush X = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FTSB flush X.
Proof. reflexivity. Qed.
#[local] Strategy transparent [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_stored_block].
Lemma e_flen : forall X, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_U.FLENA X = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_9.FLEN X.
Proof. reflexivity. Qed.

Section BridgeA.
Variables (ws hs PBL ILEN OCAP tot0 : Z).
 
Hypothesis HIL : ILEN < 2 ^ 31.
Local Notation DSR0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInvStored.dsr0 ws hs PBL ILEN OCAP tot0).

Local Ltac dopen D :=
  let B := fresh "B" in
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInvStored.dst_basics ws hs PBL ILEN OCAP tot0 _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInvStored.sr_dst _ _ _ _ _ _ _ D)) as B; decompose [and] B; clear B.

 
Lemma minb_pos : forall ds, DSR0 ds ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap32 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateBlk.MIN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf_size ds - 5) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateBlk.MIN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf_size ds - 5) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds)
  /\ 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateBlk.MIN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_pending_buf_size ds - 5) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_w_size ds) < 32769.
Proof using .
  intros ds Dd. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 ds Dd) as (_ & _ & Ews & _).
  dopen Dd.
  assert (R : 0 < MIN (ds_pending_buf_size ds - 5) (ds_w_size ds) < 32769).
  { unfold MIN. destruct (Z.ltb_spec (ds_w_size ds) (ds_pending_buf_size ds - 5)); cbv beta iota; lia. }
  split; [apply wrap32_id; lia | exact R].
Qed.

 
Lemma slen_pos : forall ds flush X, DSR0 ds -> DSR0 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hstop ds flush X = false ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflStored2.sleft X <> 0 -> 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflStored2.slen X.
Proof using .
  intros ds flush X Dd DX Hst HL.
  destruct (minb_pos ds Dd) as (EM & MB).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.hstop_false ds flush X Hst) as Hh.
  dopen DX.
  assert (SL : 0 <= sleft X) by (unfold sleft; lia).
  destruct (slen_range X SL ltac:(lia) Hh) as (Rs & _).
  destruct (Z.eq_dec (slen X) 0) as [S0|S0]; [| lia].
  exfalso. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hstop in Hst. apply Bool.orb_false_iff in Hst. destruct Hst as (_ & HB).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hbrk in HB. rewrite EM in HB.
  assert (T1 : (0 <? MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)) = true) by (apply Z.ltb_lt; lia).
  revert HB. destruct (Z.eqb_spec flush 4) as [F4|F4]; intros HB; cbv beta iota in HB.
  - 

    unfold sbrkB in HB. rewrite S0, T1 in HB. cbv [andb] in HB.
    apply Bool.negb_false_iff in HB. apply sall_spec in HB. destruct HB as (_ & HLe). rewrite S0 in HLe.
    clear - SL HL HLe. lia.
  - unfold sbrk in HB. rewrite S0, T1, Z.eqb_refl in HB.
    assert (T2 : (flush =? Z_FINISH) = false) by (apply Z.eqb_neq; unfold Z_FINISH; exact F4).
    rewrite T2 in HB. cbv [andb orb negb] in HB. discriminate HB.
Qed.

 
Lemma s3_dcall : forall X l, DSR0 X -> 0 <= l <= 1 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateInv.dcall ILEN OCAP tot0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateLz.flush_pending (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflStored2.hdr4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Trees.tr_stored_block X None 0 l) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.RefDeflStored2.slen X))).
Proof using .
  intros X l DX Hl.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 X DX) as (CTx & _ & _ & _ & _ & P0x).
  pose proof DX as [Dt _ POx].
  dopen DX.
  pose proof (tsb0_facts X l CTx ltac:(lia) ltac:(lia) ltac:(lia) Hl) as T1. cbv zeta in T1.
  destruct T1 as (CT1 & EP1 & BV1 & BB1 & PD1 & PD1').
  pose proof (hdr4_facts (tr_stored_block X None 0 l) (slen X) CT1) as T2. cbv zeta in T2.
  destruct T2 as (CT2 & EP2 & BV2 & BB2 & PD2 & _ & PO2).
  pose proof (ep_pending_out X (tr_stored_block X None 0 l) EP1) as PO1.
  assert (D2 : dst ws hs PBL ILEN OCAP tot0 (hdr4 (tr_stored_block X None 0 l) (slen X))).
  { apply (dst_ep ws hs PBL ILEN OCAP tot0 X); [exact Dt | rewrite EP2; exact EP1 | exact CT2 | | | | | |].
    - rewrite BV2, BV1. lia.
    - rewrite BB2. exact BB1.
    - rewrite PD2. lia.
    - rewrite PO2, PO1, POx, PD2, BV2, BV1. lia.
    - rewrite PD2. lia.
    - rewrite BV2, BV1. lia. }
  destruct (dst_fp ws hs PBL ILEN OCAP tot0 _ D2 ltac:(rewrite BV2, BV1; lia)) as (_ & DC & _).
  exact DC.
Qed.

 
Lemma trip_preA_of : forall ds flush X, DSR0 ds -> DSR0 X -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap X <= 2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hstop ds flush X = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_H.trip_preA ds X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hlast flush X).
Proof using .
  intros ds flush X Dd DX Hw Hst.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.hstop_false ds flush X Hst) as Hh.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.hlast_rng flush X) as Hl.
  pose proof (slen_pos ds flush X Dd DX Hst) as SP.
  set (l := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hlast flush X) in *.
  pose proof (s3_dcall X l DX Hl) as DC3.
  intros s3 s4 len' Es3 Es4 El'.
  pose proof (dc_out _ _ _ _ DC3) as DO3. rewrite <- Es3 in DO3.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 ds Dd) as (CTd & CLd & Ewsd & Epbld & _ & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 X DX) as (CTx & CLx & _ & _ & _ & P0x).
  pose proof (dc_ilen _ _ _ _ CLd) as Eild. pose proof (dc_ad _ _ _ _ CLx) as Hadx.
  dopen Dd. dopen DX. rewrite zlength_of_nat in *.
  assert (SL : 0 <= sleft X) by (unfold sleft; lia).
  destruct (slen_range X SL ltac:(lia) Hh) as (Rs & _).
  destruct (sL1_range X SL ltac:(lia)) as (Rl & _).
  assert (LR : 0 <= sL X <= slen X) by (unfold sL; destruct (Z.ltb_spec (slen X) (sleft X)); lia).
  destruct (strip_run ws hs PBL ILEN OCAP tot0 X l DX Hh Hl) as (OK & _ & _ & _).
  unfold stripG_ok in OK. cbv zeta in OK. rewrite <- Es3 in OK. rewrite <- Es4 in OK. rewrite <- El' in OK.
  destruct OK as (_ & BI & Hpd & FP & WIN & RD).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.trip_keep X l CTx ltac:(lia) ltac:(lia) ltac:(lia) Hl) as (W3 & A3).
  rewrite <- Es3 in W3, A3.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.s4_keep (negb (sleft X =? 0)) s3 (sL X)) as (W4 & A4). rewrite <- Es4 in W4, A4.
  assert (L' : 0 <= len' <= 65535).
  { rewrite El'. unfold MAX_STORED in Rl. destruct (negb (sleft X =? 0)); lia. }
  rewrite Epbld, Ewsd.
  split; [exact BI|]. split; [exact Hpd|].
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.fp_pre_of PBL OCAP ds _ Epbld ltac:(lia) FP)|].
  split.
  - intros Hn. destruct (WIN Hn) as (Wb0 & Wb1 & _ & Wo & Wao & Wt).
    split; [exact (SP Hn)|]. repeat split; lia.
  - intros Hn. destruct RD as (Ra & _ & Rao & RD).
    destruct (RD Hn) as (R1 & R2 & R3 & _ & _ & _ & Rc & _ & Rti & Rto & R4).
    split; [lia|].
    split; [exact (conj R1 (proj2 Ra))|]. split; [exact (conj R4 (proj2 Rao))|]. split; [exact R2|].
    split; [lia|]. split; [lia|].
    split; [exact Rc|]. split; [lia|]. split; [exact Rti|].
    split; [exact Rto | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.u8_in ws hs PBL ILEN OCAP tot0 ds Dd)].
Qed.

 
Lemma lpreA_of : forall ds flush, DSR0 ds -> forall n X, DSR0 X -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap X <= 2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm X) < Z.of_nat n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_H.lpreA ds flush n X.
Proof using .
  intros ds flush Dd. induction n as [|n IH]; intros X DX Hw Hn.
  - pose proof (proj2 (proj2 (proj2 (dsr0_wf ws hs PBL ILEN OCAP tot0 X DX)))) as H. cbn in Hn. lia.
  - pose proof (dsr0_wf ws hs PBL ILEN OCAP tot0 X DX) as (WF & _ & _ & _).
    cbn [DStA6a_H.lpreA]. split; [exact WF|].
    intros Hst.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.hstop_false ds flush X Hst) as Hh.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.hlast_rng flush X) as Hl.
    split; [exact (trip_preA_of ds flush X Dd DX Hw Hst)|].
    intros _.
    destruct (strip_run ws hs PBL ILEN OCAP tot0 X _ DX Hh Hl) as (_ & D' & Ao & _).
    change (DStA6a_G.stripA X (DStA6a_3.hlastA flush X)) with (stripG X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hlast flush X)).
    apply IH; [exact D' | | lia].
    change (stripG X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hlast flush X)) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.strip X (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_3.hlast flush X)).
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.strip_wrap ws hs PBL ILEN OCAP tot0 X _ DX Hl Hh). exact Hw.
Qed.

 
Lemma mpreA_of : forall ds XU, DSR0 ds -> DSR0 XU -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap XU <= 2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_T.MPREA ds XU.
Proof using HIL.
  intros ds XU Dd DU Hw.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 ds Dd) as (_ & _ & Ewsd & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 XU DU) as (_ & CLu & _).
  pose proof (dc_ilen _ _ _ _ CLu) as Eil. pose proof (dc_ad _ _ _ _ CLu) as Had.
  pose proof (dc_ad1 _ _ _ _ CLu) as Had1. pose proof (dc_ti _ _ _ _ CLu) as Hti.
  dopen DU.
  unfold DStA6a_T.MPREA. rewrite Ewsd.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.u8_win ws hs PBL ILEN OCAP tot0 XU DU)|].
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros E1; exact (proj1 (DeflInvFw.adler_ok_canon _) (Had1 E1))|].
  split; [lia|]. split; [lia|]. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.u8_in ws hs PBL ILEN OCAP tot0 XU DU).
Qed.

 
Lemma post_okA : forall ds flush XL l, DSR0 ds -> 0 <= flush <= 5 -> DSR0 XL -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap XL <= 2 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm XL) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm ds) ->
  let lst := negb (l =? 0) in
  let XU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateBlk.deflate_stored_used XL (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm ds)) in
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_N.UPREA ds XL
  /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strstart XU < 2 ^ 31 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_strm XU) < 2 ^ 32 /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_block_start XU < 2 ^ 63
  /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_wrap XU <= 2
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_K.u10_ret flush XU lst = false -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_T.MPREA ds XU /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_W.FPREA ds flush (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_T.MIDSA XU)).
Proof using HIL.
  intros ds flush XL l Dd Hfl DL Hw AL. cbv zeta.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 ds Dd) as (_ & CLd & Ewsd & Epbld & _).
  dopen Dd. dopen DL.
  assert (HA0 : 0 <= cs_avail_in (ds_strm ds) < 2 ^ 32) by lia.
  assert (Hrel : cs_avail_in (ds_strm ds) - cs_avail_in (ds_strm XL) <= cs_next_in (ds_strm XL)) by lia.
  destruct (sused_run ws hs PBL ILEN OCAP tot0 _ XL DL HA0 AL Hrel) as (_ & DU & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.used_wrap XL (cs_avail_in (ds_strm ds))) as WU.
  rewrite ds_used_eq in WU |- *.
  set (XU := used_post (cs_avail_in (ds_strm ds)) XL) in *.
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.upre_of ws hs PBL ILEN OCAP tot0 ds XL Dd DL AL)|].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 XU DU) as (_ & _ & Ewsu & _). dopen DU.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  intros _.
  split; [exact (mpreA_of ds XU Dd DU ltac:(lia))|].
  change (DStA6a_T.MIDSA XU) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_A.MIDS XU).
  rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.mids_post XU) by lia.
  destruct (smid_run ws hs PBL ILEN OCAP tot0 XU DU) as (_ & DM & _).
  destruct (sfin_run ws hs PBL ILEN OCAP tot0 flush (mid_post XU) DM Hfl) as (FO & _ & _).
  set (s := mid_post XU) in *.
  unfold fin_ok in FO. cbv zeta in FO. destruct FO as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & FC).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.hw_fields s) as (Hpbs & Hss & Hwin).
  dopen DM.
  unfold DStA6a_W.FPREA. cbv beta zeta.
  change (DStA6a_K.u9_st s) with (hwpost s).
  rewrite Ewsd.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.u8_win ws hs PBL ILEN OCAP tot0 s DM)|].
  intros Hc. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.fin_names flush (hwpost s) ltac:(lia)) as (EL & EC & ET).
  rewrite e_fcond, EC in Hc. destruct (FC Hc) as (B & Pd & _ & _ & _ & FP).
  rewrite e_ftsb, e_flen, ET, EL, Epbld. split; [exact B|]. split; [exact Pd|].
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.fp_pre_of PBL OCAP ds _ Epbld ltac:(lia) FP).
Qed.

 
Theorem stored_safeA_of_dsr0 : forall ds flush, DSR0 ds -> 0 <= flush <= 5 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA ds flush.
Proof using HIL.
  intros ds flush Dd Hfl.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.dfacts ws hs PBL ILEN OCAP tot0 ds Dd) as (_ & _ & Ewsd & _ & W0 & _).
  dopen Dd.
  assert (Hw : 0 <= ds_wrap ds <= 2) by lia.
  destruct (minb_pos ds Dd) as (EM & MB).
  assert (HMB : 0 <= wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)) < 32769) by (rewrite EM; lia).
  unfold DStA6a_YW.DSTORED_SAFEA. split; [lia|].
  unfold DStA6a_X.SPREA. split; [lia|].
  split.
  { apply (lpreA_of ds flush Dd _ ds Dd Hw). rewrite Z2Nat.id by lia. lia. }
  generalize (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflStored6u_C.loop_end ws hs PBL ILEN OCAP tot0 ds flush HMB (Z.to_nat (cs_avail_out (ds_strm ds) + 1))
                ds Dd Hw).
  generalize (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm ds) + 1)) ds flush
                (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds)))) as r.
  intros [XL l] (DL & WL & AL). cbn [fst snd] in DL, WL, AL |- *.
  exact (post_okA ds flush XL l Dd Hfl DL ltac:(rewrite WL; exact Hw) AL).
Qed.
End BridgeA.

 
Theorem sta : forall ws hs PBL ILEN OCAP tot0 f, 0 <= f <= 5 -> ILEN < 2 ^ 31 -> forall X,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflInvCore.ZB ws hs PBL ILEN OCAP tot0 X -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_status X = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.BUSY_STATE -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.ds_level X = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DStA6a_YW.DSTORED_SAFEA X f.
Proof.
  intros ws hs PBL ILEN OCAP tot0 f Hf HIL X ZX SB L0. pose proof ZX as (D & P0 & PO0).
  exact (stored_safeA_of_dsr0 ws hs PBL ILEN OCAP tot0 HIL X f
           (DeflInvCore.dcore_dsr0 _ _ _ _ _ _ X D P0 PO0 SB L0) Hf).
Qed.
