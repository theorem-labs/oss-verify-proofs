(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require DS6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdRepU ZdFrameU ZdUpdU ZdInitRstHzU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section UpdHz.
Variables (za zf hdr : Z).

 
Lemma srep_at_munch_off_hz : forall (m m' : mem) L HA pv z ds S p gh W,
  srep_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W pv 112 -> disjoint_from W S DS6u.ds6u_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  srep_at_hz za zf hdr m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh W SAt MU WM DZ DS DW DP DH DB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6u.ds6u_SIZE in *.
  unfold srep_at_hz. split; [exact (zsrep_hz_munch za zf W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [eapply fields_munch; [exact SC | exact DS6u.ds6u_layout_within | exact MU | exact DS | lia | unfold DS6u.ds6u_SIZE; lia]|].
  split; [eapply ds6u_arrays_munch; [exact AR | exact MU | eapply disjoint_from_sub; [exact DS | lia | lia | lia] | lia | lia]|].
  split; [exact TL|]. split; [exact RG|]. split; [exact DZs|]. split; [exact DB8|].
  split; [eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; exact DB | lia | right; lia | reflexivity]|].
  split; [exact BLK|].
  split; [unfold dsk_wr in *; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  exact (conj APt DIv).
Qed.

 
Lemma srep_at_upd_hz : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  zsrep_hz za zf m' pv S z' -> DS6u.ds6u_scalars m' S p (set_gzhead ds' gh) -> DS6u.ds6u_arrays m' S ds' ->
  DS6u.ds6u_pendA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesU ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP DH ZS' SC' AR' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6u.ds6u_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [unfold DS6u.ds6u_headA; rewrite EH; eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [exact PB'|].
  split; [unfold dsk_blocks_hz, dsk_bout, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

 
Lemma srep_at_upd2_hz : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  zsrep_hz za zf m' pv S z' -> DS6u.ds6u_scalars m' S p (set_gzhead ds' gh) -> DS6u.ds6u_arrays m' S ds' ->
  DS6u.ds6u_pendA m' p ds' -> DS6u.ds6u_headA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesU ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP ZS' SC' AR' PB' HD' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6u.ds6u_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [exact HD'|].
  split; [exact PB'|].
  split; [unfold dsk_blocks_hz, dsk_bout, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

 
Lemma srep_at_upd_gz0_hz : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_at_hz za zf hdr m L HA pv z ds S p gh -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  zsrep_hz za zf m' pv S z' -> DS6u.ds6u_scalars m' S p (set_gzhead ds' 0) -> DS6u.ds6u_arrays m' S ds' ->
  DS6u.ds6u_pendA m' p ds' ->
  ds_gzhead ds' = 0 -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesU ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at_hz za zf hdr m' L HA pv z' ds' S p 0.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP DH ZS' SC' AR' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|].
  split; [unfold gzh_addr; rewrite EG; reflexivity|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6u.ds6u_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6u.ds6u_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [unfold DS6u.ds6u_headA; rewrite EH; eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [exact PB'|].
  split; [unfold dsk_blocks_hz, dsk_bout, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

 
Lemma srep_at_set_strm_hz : forall (m : mem) L HA pv z ds S p gh c,
  srep_at_hz za zf hdr m L HA pv z ds S p gh -> srep_at_hz za zf hdr m L HA pv z (set_strm ds c) S p gh.
Proof. intros m L HA pv z ds S p gh c H. exact H. Qed.
End UpdHz.
