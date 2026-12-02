(* mmap-port (C2p,            deflateInit2_ at a hook kind on the PLAIN image, mapped one to one from        's
   generic C2 files): the P twin of        's                      (env39 draft, md5         ), by        's                  
   (the image's modules and names);        's comment follows as the U text. NEW. *)
(* (U)         (C2, deflateInit2_ at a hook kind;          ): ZdInitRstU's representation of the state deflateInit2_ hands to
   deflateReset, generic in the hook kind: srep_atI / srep_atI0 and their four transport lemmas over ZdRepU's `_hz` names
   (zsrep_hz za zf, dsk_blocks_hz hdr, srep_at_hz za zf hdr), the bodies ZdInitRstU's (tools:                 ). The
   hook-free parts (ds6u_scalarsI, dsk_rangesI, dsizesUI, dsk_invI) are ZdInitRstU's own. ZdInitRstU itself (the fa
   instance) is unchanged. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p TrInit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRepP ZdFrameP ZdUpdP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdInitRstP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section Hz.
Variables (za zf hdr : Z).

(** the z_stream, across stores apart from it (ZdFrameP.zsrep_munch at a hook kind) *)
Lemma zsrep_hz_munch : forall W (m m' : mem) pv S z,
  zsrep_hz za zf m pv S z -> munch W m m' -> wmono psegs m m' -> disjoint_from W pv 112 -> zsrep_hz za zf m' pv S z.
Proof.
  intros W m m' pv S z ZS MU WM D. unfold zsrep_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & Ema & C9) & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    apply (disjoint_from_sub W pv 112); first [exact D | lia]. }
  split; [apply T; [exact C1| lia| cbn; lia]|].
  split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|].
  split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [apply T; [exact C5| lia| cbn; lia]|].
  split; [apply T; [exact C6| lia| cbn; lia]|].
  split; [apply T; [exact C7| lia| cbn; lia]|].
  split; [apply T; [exact C8| lia| cbn; lia]|].
  split; [exists ma; split; [exact Ema| apply T; [exact C9| lia| cbn; lia]]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T; first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

(** the z_stream deflateInit2_ hands to deflateReset: state / zalloc / zfree / opaque hold their values; the counters,
    msg, data_type and adler, which deflateResetKeep stores before any read, are writable cells with ANY value
    (compress2's stream carries junk there, dsl.c's new_stream zeros); the cursors as in zsrep_hz *)
Definition zsrepI_hz (m : mem) (pv S : Z) : Prop :=
  rw_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 S)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__zalloc) [C8 (Z_to_bv 64 za)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__zfree) [C8 (Z_to_bv 64 zf)]
  /\ rw_cells psegs m (pv + AddrP.o_z_stream__opaque) [C8 (Z_to_bv 64 0)]
  /\ (exists ti to dt ad ms : word,
        rw_cells psegs m (pv + AddrP.o_z_stream__total_in) [C8 ti] /\ rw_cells psegs m (pv + AddrP.o_z_stream__total_out) [C8 to]
        /\ rw_cells psegs m (pv + AddrP.o_z_stream__data_type) [C4 dt] /\ rw_cells psegs m (pv + AddrP.o_z_stream__adler) [C8 ad]
        /\ rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 ms])
  /\ (exists ni ai no ao rs : word,
        rw_cells psegs m (pv + AddrP.o_z_stream__next_in) [C8 ni] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_in) [C4 ai]
        /\ rw_cells psegs m (pv + AddrP.o_z_stream__next_out) [C8 no] /\ rw_cells psegs m (pv + AddrP.o_z_stream__avail_out) [C4 ao]
        /\ rw_cells psegs m (pv + AddrP.o_z_stream__reserved) [C8 rs])
  /\ 0 < pv /\ pv mod 8 = 0 /\ pv + 2^8 <= 2^64.

Lemma zsrepI_of : forall (m : mem) pv S z, zsrep_hz za zf m pv S z -> zsrepI_hz m pv S.
Proof.
  intros m pv S z ZS. unfold zsrep_hz in ZS.
  destruct ZS as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & (ma & _ & C9) & CU & _ & _ & _ & _ & R).
  unfold zsrepI_hz. split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|].
  split; [exists (Z_to_bv 64 (zs_total_in z)), (Z_to_bv 64 (zs_total_out z)), (Z_to_bv 64 (zs_data_type z)),
            (Z_to_bv 64 (zs_adler z)), (Z_to_bv 64 ma);
          split; [exact C5|]; split; [exact C6|]; split; [exact C7|]; split; [exact C8 | exact C9]|].
  split; [exact CU | exact R].
Qed.

Lemma zsrepI_hz_munch : forall W (m m' : mem) pv S,
  zsrepI_hz m pv S -> munch W m m' -> wmono psegs m m' -> disjoint_from W pv 112 -> zsrepI_hz m' pv S.
Proof.
  intros W m m' pv S ZS MU WM D. unfold zsrepI_hz in *.
  destruct ZS as (C1 & C2 & C3 & C4 & (ti & to & dt & ad & ms & E1 & E2 & E3 & E4 & E5)
                  & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & R).
  assert (T : forall off cs, rw_cells psegs m (pv + off) cs -> 0 <= off -> off + Z.of_nat (cells_size cs) <= 112 ->
                 rw_cells psegs m' (pv + off) cs).
  { intros off cs H O1 O2. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    apply (disjoint_from_sub W pv 112); first [exact D | lia]. }
  split; [apply T; [exact C1| lia| cbn; lia]|].
  split; [apply T; [exact C2| lia| cbn; lia]|].
  split; [apply T; [exact C3| lia| cbn; lia]|].
  split; [apply T; [exact C4| lia| cbn; lia]|].
  split; [exists ti, to, dt, ad, ms; repeat match goal with |- _ /\ _ => split end; apply T; first [eassumption | lia | cbn; lia]|].
  split; [exists ni, ai, no, ao, rs; repeat match goal with |- _ /\ _ => split end; apply T; first [eassumption | lia | cbn; lia]|].
  exact R.
Qed.

Definition srep_atI_hz (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop :=
    zsrep_hz za zf m pv S z
    /\ DSLayout.p_strm p = pv
    /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
    /\ gzh_addr HA (ds_gzhead ds) gh
    /\ DS6p.ds6p_scalars m S p (set_gzhead ds gh) /\ DS6p.ds6p_arrays m S ds /\ tree_lens ds /\ dsk_rangesI ds
    /\ dsizesUI ds /\ dsk_bytes ds
    /\ DS6p.ds6p_windowA m p ds /\ DS6p.ds6p_prevA m p ds /\ DS6p.ds6p_headA m p ds /\ DS6p.ds6p_pendA m p ds
    /\ dsk_blocks_hz hdr L ds S p /\ dsk_wr m ds S p /\ dsk_apart pv S p ds /\ dsk_invI ds S p.

(** r2: the state deflateInit2_ hands to deflateReset: srep_atI with the six descriptor fields free *)
Definition srep_atI0_hz (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop :=
    zsrepI_hz m pv S
    /\ DSLayout.p_strm p = pv
    /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
    /\ gzh_addr HA (ds_gzhead ds) gh
    /\ ds6u_scalarsI m S p (set_gzhead ds gh) /\ DS6p.ds6p_arrays m S ds /\ tree_lens ds /\ dsk_rangesI ds
    /\ dsizesUI ds /\ dsk_bytes ds
    /\ DS6p.ds6p_windowA m p ds /\ DS6p.ds6p_prevA m p ds /\ DS6p.ds6p_headA m p ds /\ DS6p.ds6p_pendA m p ds
    /\ dsk_blocks_hz hdr L ds S p /\ dsk_wr m ds S p /\ dsk_apart pv S p ds /\ dsk_invI ds S p.

(** across deflateResetKeep: the struct / pending buffer / z_stream rewritten, the three other arrays kept (r2: from
    the entry form; the old scalars are not read) *)
Lemma srepI_upd_hz : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_atI0_hz m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  zsrep_hz za zf m' pv S z' -> DS6p.ds6p_scalars m' S p (set_gzhead ds' gh) -> DS6p.ds6p_arrays m' S ds' -> DS6p.ds6p_pendA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_rangesI ds' -> dsizesUI ds' -> dsk_bytes ds' -> dsk_invI ds' S p ->
  srep_atI_hz m' L HA pv z' ds' S p gh.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP DH ZS' SC' AR' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold srep_atI_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_headA; rewrite EH; eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [exact PB'|].
  split; [unfold dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** across lm_init (head rewritten): the full srep_at, from the new state's invariants *)
Lemma srepI_upd2_hz : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_atI_hz m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  zsrep_hz za zf m' pv S z' -> DS6p.ds6p_scalars m' S p (set_gzhead ds' gh) -> DS6p.ds6p_arrays m' S ds' -> DS6p.ds6p_pendA m' p ds' ->
  DS6p.ds6p_headA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesP ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at_hz za zf hdr m' L HA pv z' ds' S p gh.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP ZS' SC' AR' PB' HD' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [exact HD'|].
  split; [exact PB'|].
  split; [unfold dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** across a change away from the stream (a frame, a callee's stack) *)
Lemma srepI_munch_off_hz : forall (m m' : mem) L HA pv z ds S p gh W,
  srep_atI_hz m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S DS6p.ds6p_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  srep_atI_hz m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh W SAt MU WM DZ DS DW DP DH DB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold DS6p.ds6p_SIZE in *.
  unfold srep_atI_hz. split; [exact (zsrep_hz_munch W m m' pv S z ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [eapply fields_munch; [exact SC | exact DS6p.ds6p_layout_within | exact MU | exact DS | lia | unfold DS6p.ds6p_SIZE; lia]|].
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

(** the same for the entry form *)
Lemma srepI0_munch_off_hz : forall (m m' : mem) L HA pv z ds S p gh W,
  srep_atI0_hz m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S DS6p.ds6p_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  srep_atI0_hz m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh W SAt MU WM DZ DS DW DP DH DB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & (d & SC) & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt
                   & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold DS6p.ds6p_SIZE in *.
  unfold srep_atI0_hz. split; [exact (zsrepI_hz_munch W m m' pv S ZS MU WM DZ)|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [exists d; eapply fields_munch; [exact SC | exact DS6p.ds6p_layout_within | exact MU | exact DS | lia
                                         | unfold DS6p.ds6p_SIZE; lia]|].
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

End Hz.

(** the fa instances: srep_atI is ZdInitRstU's by conversion; the laid srep_atI0 (zsrep with the model's counters)
    implies the generic entry form (zsrepI: any counters) *)
Lemma srep_atI_hz_fa : forall m L HA pv z ds S p gh,
  srep_atI_hz AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook HOOK_HDR m L HA pv z ds S p gh <-> srep_atI m L HA pv z ds S p gh.
Proof. intros. reflexivity. Qed.
Lemma srep_atI0_hz_of_fa : forall m L HA pv z ds S p gh,
  srep_atI0 m L HA pv z ds S p gh -> srep_atI0_hz AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook HOOK_HDR m L HA pv z ds S p gh.
Proof.
  intros m L HA pv z ds S p gh H. destruct H as (ZS & R). split; [exact (zsrepI_of _ _ m pv S z ZS) | exact R].
Qed.
