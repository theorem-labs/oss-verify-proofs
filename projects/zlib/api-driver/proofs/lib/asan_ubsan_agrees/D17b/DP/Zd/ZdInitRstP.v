(*         (Part D, ZD_P_SMALLS,           ): the P twin of                  (                           the image's modules and names; the hook / walk P twins of pc-inflate and mmap-port). NEW.
   The U text's comment follows. *)
(* (U)              (Part D,           ): deflateInit2_ LAYER B, part 1: the representation of the state deflateInit2_ hands
   to deflateReset. Its struct is a fresh grant: the fields deflateInit2_ stores hold their values, every other field
   holds the grant's bytes. srep_at (ZdRepU) asks model invariants of fields the reset has not written yet (strstart,
   lookahead, window_size, pending / pending_out, bi_valid / bi_buf), and the grant's bytes need not meet them.
   [srep_atI] is srep_at with those invariants left out ([dsk_rangesI], [dsizesUI], [dsk_invI]); everything else is
   srep_at's, conjunct for conjunct, so the reset's proofs (ZdResetU, ZdReset2U) carry over with their shape.
   [srepI_upd]: across deflateResetKeep (srep_atI to srep_atI); [srepI_upd2]: across lm_init, which writes the rest, to
   the full srep_at. *)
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
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** r2: the struct's scalars with _tr_init's six fields free (the three descriptors' dyn_tree / stat_desc pointers,
    junk in a fresh grant until deflateResetKeep's _tr_init stores them): TrInit6p.BRi6p's form *)
Definition ds6u_scalarsI (m : mem) (S : Z) (p : DSLayout.ds_ptrs) (ds : deflate_state) : Prop :=
  exists d, MemRel.fields DPImg.psegs m S DSLayout.dsl_layout (TrInit6p.dvals6p ds p S d).

Lemma list_upd_same' : forall {A} (l : list A) k d, MemRel.list_upd l k (nth k l d) = l.
Proof.
  intros A l. induction l as [|x l IH]; intros k d; [destruct k; reflexivity|].
  destruct k as [|k]; cbn [MemRel.list_upd nth]; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma scalarsI_of : forall (m : mem) S p ds, DS6p.ds6p_scalars m S p ds -> ds6u_scalarsI m S p ds.
Proof.
  intros m S p ds H.
  exists (nth 37 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 39 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 40 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 42 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 43 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0,
          nth 45 (DSLayout.dsl_vals AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc ds p S) 0).
  unfold TrInit6p.dvals6p. cbv beta iota zeta. rewrite !list_upd_same'. exact H.
Qed.

(** dsk_ranges without strstart *)
Definition dsk_rangesI (ds : deflate_state) : Prop :=
  -2^31 <= ds_status ds < 2^31 /\ 0 <= ds_pending ds < 2^64 /\ -2^31 <= ds_bi_valid ds < 2^31
  /\ -2^31 <= ds_wrap ds < 2^31 /\ 0 <= ds_w_bits ds < 2^31
  /\ 0 <= ds_hash_bits ds < 2^31 /\ -2^31 <= ds_level ds < 2^31.

(** dsizesP without window_size *)
Definition dsizesUI (ds : deflate_state) : Prop :=
  9 <= ds_w_bits ds <= 15 /\ 8 <= ds_hash_bits ds <= 16
  /\ ds_w_size ds = 2 ^ ds_w_bits ds /\ ds_w_mask ds = ds_w_size ds - 1
  /\ ds_hash_size ds = 2 ^ ds_hash_bits ds /\ ds_hash_mask ds = ds_hash_size ds - 1
  /\ ds_hash_shift ds = (ds_hash_bits ds + 2) / 3
  /\ ds_lit_bufsize ds = 2 ^ (ds_hash_bits ds - 1)
  /\ arr_len (ds_window ds) = 2 * ds_w_size ds /\ arr_len (ds_prev ds) = ds_w_size ds
  /\ arr_len (ds_head ds) = ds_hash_size ds /\ arr_len (ds_pending_buf ds) = 4 * ds_lit_bufsize ds
  /\ ds_pending_buf_size ds = 4 * ds_lit_bufsize ds.

(** dsk_inv without bi_valid / bi_buf, pending_out / pending, strstart / lookahead; high_water = 0 *)
Definition dsk_invI (ds : deflate_state) (S : Z) (p : DSLayout.ds_ptrs) : Prop :=
  -2 <= ds_wrap ds <= 2 /\ 0 <= ds_level ds <= 9
  /\ DSLayout.p_prev p mod 2 = 0 /\ DSLayout.p_head p mod 2 = 0
  /\ ((0 < S /\ S + DS6p.ds6p_SIZE <= AddrP.img_lo) \/ AddrP.img_hi <= S) /\ S + DS6p.ds6p_SIZE <= 2^47
  /\ ((0 < DSLayout.p_window p /\ DSLayout.p_window p + arr_len (ds_window ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_window p)
  /\ DSLayout.p_window p + arr_len (ds_window ds) <= 2^47
  /\ ((0 < DSLayout.p_prev p /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_prev p)
  /\ DSLayout.p_prev p + 2 * arr_len (ds_prev ds) <= 2^47
  /\ ((0 < DSLayout.p_head p /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_head p)
  /\ DSLayout.p_head p + 2 * arr_len (ds_head ds) <= 2^47
  /\ ((0 < DSLayout.p_pending_buf p /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= AddrP.img_lo)
      \/ AddrP.img_hi <= DSLayout.p_pending_buf p)
  /\ DSLayout.p_pending_buf p + arr_len (ds_pending_buf ds) <= 2^47
  /\ ds_high_water ds = 0.

Definition srep_atI (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop :=
    zsrep m pv S z
    /\ DSLayout.p_strm p = pv
    /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
    /\ gzh_addr HA (ds_gzhead ds) gh
    /\ DS6p.ds6p_scalars m S p (set_gzhead ds gh) /\ DS6p.ds6p_arrays m S ds /\ tree_lens ds /\ dsk_rangesI ds
    /\ dsizesUI ds /\ dsk_bytes ds
    /\ DS6p.ds6p_windowA m p ds /\ DS6p.ds6p_prevA m p ds /\ DS6p.ds6p_headA m p ds /\ DS6p.ds6p_pendA m p ds
    /\ dsk_blocks L ds S p /\ dsk_wr m ds S p /\ dsk_apart pv S p ds /\ dsk_invI ds S p.

(** r2: the state deflateInit2_ hands to deflateReset: srep_atI with the six descriptor fields free *)
Definition srep_atI0 (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (ds : deflate_state)
    (S : Z) (p : DSLayout.ds_ptrs) (gh : Z) : Prop :=
    zsrep m pv S z
    /\ DSLayout.p_strm p = pv
    /\ 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
    /\ gzh_addr HA (ds_gzhead ds) gh
    /\ ds6u_scalarsI m S p (set_gzhead ds gh) /\ DS6p.ds6p_arrays m S ds /\ tree_lens ds /\ dsk_rangesI ds
    /\ dsizesUI ds /\ dsk_bytes ds
    /\ DS6p.ds6p_windowA m p ds /\ DS6p.ds6p_prevA m p ds /\ DS6p.ds6p_headA m p ds /\ DS6p.ds6p_pendA m p ds
    /\ dsk_blocks L ds S p /\ dsk_wr m ds S p /\ dsk_apart pv S p ds /\ dsk_invI ds S p.

(** across deflateResetKeep: the struct / pending buffer / z_stream rewritten, the three other arrays kept (r2: from
    the entry form; the old scalars are not read) *)
Lemma srepI_upd : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_atI0 m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  zsrep m' pv S z' -> DS6p.ds6p_scalars m' S p (set_gzhead ds' gh) -> DS6p.ds6p_arrays m' S ds' -> DS6p.ds6p_pendA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds -> ds_head ds' = ds_head ds ->
  arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_rangesI ds' -> dsizesUI ds' -> dsk_bytes ds' -> dsk_invI ds' S p ->
  srep_atI m' L HA pv z' ds' S p gh.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP DH ZS' SC' AR' PB' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold srep_atI. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_headA; rewrite EH; eapply arr_munch; [exact HD | exact MU | exact DH | lia | right; lia | reflexivity]|].
  split; [exact PB'|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** across lm_init (head rewritten): the full srep_at, from the new state's invariants *)
Lemma srepI_upd2 : forall (m m' : mem) L HA pv z z' ds ds' S p gh W,
  srep_atI m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  zsrep m' pv S z' -> DS6p.ds6p_scalars m' S p (set_gzhead ds' gh) -> DS6p.ds6p_arrays m' S ds' -> DS6p.ds6p_pendA m' p ds' ->
  DS6p.ds6p_headA m' p ds' ->
  ds_gzhead ds' = ds_gzhead ds -> ds_window ds' = ds_window ds -> ds_prev ds' = ds_prev ds ->
  arr_len (ds_head ds') = arr_len (ds_head ds) -> arr_len (ds_pending_buf ds') = arr_len (ds_pending_buf ds) ->
  ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds -> ds_prev_blk ds' = ds_prev_blk ds ->
  ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  tree_lens ds' -> dsk_ranges ds' -> dsizesP ds' -> dsk_bytes ds' -> dsk_inv ds' S p ->
  srep_at m' L HA pv z' ds' S p gh.
Proof.
  intros m m' L HA pv z z' ds ds' S p gh W SAt MU WM DW DP ZS' SC' AR' PB' HD' EG EW EP EH EB ES EWB EPB EHB EBB
    TL' RG' DZ' DB' DI'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold srep_at, srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [rewrite EG; exact GZ|].
  split; [exact SC'|]. split; [exact AR'|]. split; [exact TL'|]. split; [exact RG'|]. split; [exact DZ'|]. split; [exact DB'|].
  split; [unfold DS6p.ds6p_windowA; rewrite EW; eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; exact DW | lia | right; lia | reflexivity]|].
  split; [unfold DS6p.ds6p_prevA; rewrite EP; eapply arr_munch; [exact PA | exact MU | exact DP | lia | right; lia | reflexivity]|].
  split; [exact HD'|].
  split; [exact PB'|].
  split; [unfold dsk_blocks, dsk_blocks_hz, dsk_bout, LibInvD.def_blks in *; rewrite ES, EWB, EPB, EHB, EBB, EW, EP, EH, EB; exact BLK|].
  split; [unfold dsk_wr in *; rewrite EW, EP, EH, EB; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  split; [unfold dsk_apart in *; rewrite EW, EP, EH, EB; exact APt | exact DI'].
Qed.

(** across a change away from the stream (a frame, a callee's stack) *)
Lemma srepI_munch_off : forall (m m' : mem) L HA pv z ds S p gh W,
  srep_atI m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S DS6p.ds6p_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  srep_atI m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh W SAt MU WM DZ DS DW DP DH DB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold DS6p.ds6p_SIZE in *.
  unfold srep_atI. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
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
Lemma srepI0_munch_off : forall (m m' : mem) L HA pv z ds S p gh W,
  srep_atI0 m L HA pv z ds S p gh -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W pv 112 -> disjoint_from W S DS6p.ds6p_SIZE ->
  disjoint_from W (DSLayout.p_window p) (arr_len (ds_window ds)) ->
  disjoint_from W (DSLayout.p_prev p) (2 * arr_len (ds_prev ds)) ->
  disjoint_from W (DSLayout.p_head p) (2 * arr_len (ds_head ds)) ->
  disjoint_from W (DSLayout.p_pending_buf p) (arr_len (ds_pending_buf ds)) ->
  srep_atI0 m' L HA pv z ds S p gh.
Proof.
  intros m m' L HA pv z ds S p gh W SAt MU WM DZ DS DW DP DH DB.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & (d & SC) & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt
                   & DIv).
  pose proof DIv as (_ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU & _).
  unfold DS6p.ds6p_SIZE in *.
  unfold srep_atI0. split; [exact (zsrep_munch W m m' pv S z ZS MU WM DZ)|].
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
