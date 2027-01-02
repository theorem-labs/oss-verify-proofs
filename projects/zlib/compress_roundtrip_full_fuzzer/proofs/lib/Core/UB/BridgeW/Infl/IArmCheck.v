(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                          (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(* BridgeW twin of                          (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmCheck — pair I11 of           CHECK, LENGTH and DONE.

    CHECK reads the Adler-32 trailer, counts this call's output into [total_out]/[total],
    folds it into the check value (S5's [iadler32_upd] against RT's [adler32_z]:
    [BrAdler.br_iadler32_upd], with the check value canonical since HEAD set it to 1),
    restarts the [out]         , compares, and falls through LENGTH (no body: [flags = 0])
    to DONE, which leaves with [Z_STREAM_END] in the [ifin] state.

    The two Adler-32 spellings agree only on bytes (computed: S5's
    [iadler32_upd 1 [      ;3] = 450825585], RT's [adler32_z 1 false [      ;3] =
    450825555]), so CHECK needs the written output to be bytes: [arm_CHECK_ok_x] takes it as
    a hypothesis, and [icore]'s last conjunct (RT's output buffer holds bytes) supplies it.

            (R2 B1): a gzip stream (wrap 6) ends in the CRC-32 trailer and ISIZE: [arm_CHECK_gz_ok_x] (S5's
    [icrc32_upd] against RT's [crc32_z] by g-residue's [BrCrc.br_crc32_upd], on bytes, from any check value; the
    flags are never 0 there, so LENGTH reads ISIZE against [total]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GtAdlerChunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields Core.BridgeM.BrAdler
  Core.BridgeM.BrCrc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmHeadKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IGzKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.
(* I3a stage 3 (pc-inflate           ): a guard, so that a slow tactic names its line (600, the fleet's raised value) *)

(* ------------------------------------------------------------------------- *)
(* Values                                                                    *)
(* ------------------------------------------------------------------------- *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
(* [lia] need not look for quotients in this file. *)
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma land_bound : forall x m n, 0 <= n -> 0 <= m < 2 ^ n -> 0 <= Z.land x m < 2 ^ n.
Proof.
  intros x m n Hn Hm.
  assert (E : Z.land m (Z.ones n) = m) by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- E, Z.land_assoc, Z.land_ones by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

(** S5's [ZSWAP32] wraps a sum of four byte lanes, below [2^32], to 64 bits. *)
Lemma zswap_eq : forall x, ubsan_halts.ZlibSpec.zmodel.InflateState.ZSWAP32 x = UB.Spec.PngModel.Inflate.zswap32 x.
Proof.
  intros x. unfold ubsan_halts.ZlibSpec.zmodel.InflateState.ZSWAP32, UB.Spec.PngModel.Inflate.zswap32.
  pose proof (land_bound (Z.shiftr x 24) 255 8 ltac:(lia) ltac:(cbn; lia)) as H1.
  pose proof (land_bound (Z.shiftr x 8) 65280 16 ltac:(lia) ltac:(cbn; lia)) as H2.
  pose proof (land_bound x 65280 16 ltac:(lia) ltac:(cbn; lia)) as H3.
  pose proof (land_bound x 255 8 ltac:(lia) ltac:(cbn; lia)) as H4.
  rewrite !Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256 in *. change (2 ^ 16) with 65536 in *.
  change (2 ^ 24) with 16777216. apply wrap64_id. lia.
Qed.

Lemma adwf1 : GtAdlerChunk.AdWf 1.
Proof.
  unfold GtAdlerChunk.AdWf, Checksum.ADLER_BASE.
  change (Z.land 1 65535) with 1. change (Z.land (Z.shiftr 1 16) 65535) with 0. lia.
Qed.

(** The check value CHECK folds in: S5's [iadler32_upd] over its output array against RT's
    [adler32_z] over its output, on the [n = put] bytes written this call. *)
Lemma check_slice_eq : forall c q n,
  arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf c) (UB.Spec.PngModel.Inflate.o_buf
    (UB.Spec.PngModel.Inflate.q_ob q)) 0 n -> n = UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q) -> 0
    <= n ->
  (forall i, 0 <= i < n -> 0 <= UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q) i < 256) ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.iadler32_upd 1 (arr_slice (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf
    c) (n - n) n)
  = UB.Spec.PngModel.Inflate.upd_check 0 1 (UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q)
    (UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q) - n) n).
Proof.
  intros c q n Hrel Hn Hn0 Hob.
  unfold UB.Spec.PngModel.Inflate.upd_check. change (0 =? 0) with true. cbv beta iota.
  rewrite <- Hn, Z.sub_diag. unfold UB.Spec.PngModel.Inflate.ob_slice.
  rewrite (arr_rel_slice _ _ 0 n 0 n Hrel) by lia.
  apply BrAdler.br_iadler32_upd; [exact adwf1|].
  intros x Hx. apply in_map_iff in Hx. destruct Hx as (k & <- & Hk). apply in_seq in Hk.
  apply Hob. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* LENGTH (no body for a zlib stream) and DONE                               *)
(* ------------------------------------------------------------------------- *)

Lemma s5_length_done : forall S C R, ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags S = 0 ->
  InflateArmsU.arm_LENGTH (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW S C R)
  = ubsan_halts.ZlibSpec.zmodel.InflateState.ALeave (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode S ubsan_halts.ZlibSpec.zmodel.InflateState.DONE) C
    (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_ret R Z_STREAM_END)).
Proof.
  intros S C R Hf. unfold InflateArmsU.arm_LENGTH. s5run. rewrite Hf.
  change (negb (0 =? 0)) with false. rewrite andb_false_r. cbv beta iota.
  s5run. unfold InflateArmsU.arm_DONE. s5run. reflexivity.
Qed.

Lemma rt_length_done : forall q, UB.Spec.PngModel.Inflate.h_flags (UB.Spec.PngModel.Inflate.s_hdr
  (UB.Spec.PngModel.Inflate.q_st q)) = 0 ->
  UB.Spec.PngModel.Inflate.inf_LENGTH q = UB.Spec.PngModel.Inflate.inf_DONE (UB.Spec.PngModel.Inflate.qmode q
    UB.Spec.PngModel.Inflate.M_DONE).
Proof.
  intros q Hf. unfold UB.Spec.PngModel.Inflate.inf_LENGTH. cbv zeta. rewrite Hf.
  change (negb (0 =? 0)) with false. rewrite andb_false_r. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The state the trip leaves in                                              *)
(* ------------------------------------------------------------------------- *)

End RtBudS.
(** The fields of an updated state, call or register record, by [cbn].  [autorewrite] with the lemmas of [S5IFields]
    gives the same goal, but goes through all clauses of the relation once for each lemma. *)
Local Ltac fields_cbn :=
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.is_mode ubsan_halts.ZlibSpec.zmodel.InflateState.is_last
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap ubsan_halts.ZlibSpec.zmodel.InflateState.is_havedict
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags ubsan_halts.ZlibSpec.zmodel.InflateState.is_dmax
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_check ubsan_halts.ZlibSpec.zmodel.InflateState.is_total
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_head
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits ubsan_halts.ZlibSpec.zmodel.InflateState.is_wsize
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_whave ubsan_halts.ZlibSpec.zmodel.InflateState.is_wnext
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_window ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_hold ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_length ubsan_halts.ZlibSpec.zmodel.InflateState.is_offset
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_extra ubsan_halts.ZlibSpec.zmodel.InflateState.is_lencode
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_distcode ubsan_halts.ZlibSpec.zmodel.InflateState.is_lenbits
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_distbits ubsan_halts.ZlibSpec.zmodel.InflateState.is_ncode
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_nlen ubsan_halts.ZlibSpec.zmodel.InflateState.is_ndist
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_have ubsan_halts.ZlibSpec.zmodel.InflateState.is_next
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_lens ubsan_halts.ZlibSpec.zmodel.InflateState.is_work
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_codes ubsan_halts.ZlibSpec.zmodel.InflateState.is_sane
         ubsan_halts.ZlibSpec.zmodel.InflateState.is_back
       ubsan_halts.ZlibSpec.zmodel.InflateState.is_was ubsan_halts.ZlibSpec.zmodel.InflateState.is_self_blk
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode ubsan_halts.ZlibSpec.zmodel.InflateState.iset_check
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_total ubsan_halts.ZlibSpec.zmodel.InflateState.iset_flags
         ubsan_halts.ZlibSpec.zmodel.InflateState.iset_length ubsan_halts.ZlibSpec.zmodel.InflateState.iset_wbits
       ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_in
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_in ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_next_out ubsan_halts.ZlibSpec.zmodel.InflateState.ic_avail_out
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_in
       ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out ubsan_halts.ZlibSpec.zmodel.InflateState.ic_adler
         ubsan_halts.ZlibSpec.zmodel.InflateState.ic_data_type ubsan_halts.ZlibSpec.zmodel.InflateState.ic_msg
         ubsan_halts.ZlibSpec.zmodel.InflateState.icset_adler ubsan_halts.ZlibSpec.zmodel.InflateState.icset_total_out
       ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
         ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret
       ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold
         ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out ubsan_halts.ZlibSpec.zmodel.InflateState.irset_ret].

Ltac check_post_tac s c r Hb1 Hin1 :=
  destruct (brel_rng _ _ Hb1) as (Hbr1 & Hhr1 & Hn1 & Hv1 & Hnv1);
  unfold ifin, ifin_out, icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in *;
  cbv zeta in *; cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  clear_wrapcl;
  fields_cbn;
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret];
  rt_cbn; rewrite ?Hin1;
  match goal with
  | Ht : ubsan_halts.ZlibSpec.zmodel.InflateState.is_total s = 0, Hto :
    ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c = 0 |- _ => rewrite Ht, Hto
  end;
  rewrite !Z.add_0_l, (wrap64_id (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)) by lia;
  conjs;
  (* I3a stage 3: ifin reads no frame clause and no wrap; dropping them keeps lia's case split small *)
  clear_wrapcl;
  try solve [ assumption | reflexivity | lia | (left; split; solve [assumption | reflexivity | lia]) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** After LENGTH and DONE, when CHECK folded output into the check value. *)
Lemma check_post_u : forall s c r q b ck,
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) q -> brel (wbr
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) b) b ->
  ZBitsIn.br_in b = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) ->
  ZBitsIn.br_next b + ZBitsIn.br_have b = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) ->
  ifin (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_check
                   (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_total s (wrap64
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.is_total s +
                     ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r))) ck)
                     ubsan_halts.ZlibSpec.zmodel.InflateState.LENGTH) ubsan_halts.ZlibSpec.zmodel.InflateState.DONE)
               (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_adler
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_total_out c (wrap64
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c +
                 ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r))) ck)
               (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold
                   (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out (setbr r b)
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r))
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)) 0) 0) Z_STREAM_END))
       (UB.Spec.PngModel.Inflate.qset_ret (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qmode
         (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_out (UB.Spec.PngModel.Inflate.qcheck
           (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_z (UB.Spec.PngModel.Inflate.qset_br q b)
             (UB.Spec.PngModel.Inflate.zset_tout (UB.Spec.PngModel.Inflate.q_z q) (UB.Spec.PngModel.Inflate.z_tout
             (UB.Spec.PngModel.Inflate.q_z q) + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)))
                       (UB.Spec.PngModel.Inflate.set_total (UB.Spec.PngModel.Inflate.q_st q)
                         (UB.Spec.PngModel.Inflate.h_total (UB.Spec.PngModel.Inflate.s_hdr
                         (UB.Spec.PngModel.Inflate.q_st q)) + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r))) ck)
           (UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q))) (ZBitsIn.br_initbits b))
             UB.Spec.PngModel.Inflate.M_LENGTH) UB.Spec.PngModel.Inflate.M_DONE) Base.Z_STREAM_END).
Proof. intros s c r q b ck Hc Hb1 Hin1 Hsum1. check_post_tac s c r Hb1 Hin1. Qed.

(** The same when nothing was written ([put = 0]): the check value is not touched. *)
Lemma check_post_n : forall s c r q b,
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) q -> brel (wbr
    (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) b) b ->
  ZBitsIn.br_in b = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) ->
  ZBitsIn.br_next b + ZBitsIn.br_have b = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) ->
  ifin (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
                   (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_total s (wrap64
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.is_total s +
                     ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)))
                     ubsan_halts.ZlibSpec.zmodel.InflateState.LENGTH) ubsan_halts.ZlibSpec.zmodel.InflateState.DONE)
               (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_total_out c (wrap64
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c +
                 ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)))
               (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_ret (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits
                 (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold
                   (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out (setbr r b)
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r))
                     (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)) 0) 0) Z_STREAM_END))
       (UB.Spec.PngModel.Inflate.qset_ret (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qmode
         (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qset_out
           (UB.Spec.PngModel.Inflate.qset_st (UB.Spec.PngModel.Inflate.qset_z (UB.Spec.PngModel.Inflate.qset_br q b)
             (UB.Spec.PngModel.Inflate.zset_tout (UB.Spec.PngModel.Inflate.q_z q) (UB.Spec.PngModel.Inflate.z_tout
             (UB.Spec.PngModel.Inflate.q_z q) + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)))
                       (UB.Spec.PngModel.Inflate.set_total (UB.Spec.PngModel.Inflate.q_st q)
                         (UB.Spec.PngModel.Inflate.h_total (UB.Spec.PngModel.Inflate.s_hdr
                         (UB.Spec.PngModel.Inflate.q_st q)) + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)))
           (UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q))) (ZBitsIn.br_initbits b))
             UB.Spec.PngModel.Inflate.M_LENGTH) UB.Spec.PngModel.Inflate.M_DONE) Base.Z_STREAM_END).
Proof. intros s c r q b Hc Hb1 Hin1 Hsum1. check_post_tac s c r Hb1 Hin1. Qed.

(* ------------------------------------------------------------------------- *)
(* The gzip trailer (       , R2 B1)                                         *)
(* ------------------------------------------------------------------------- *)

(** The output CRC-32 CHECK folds in at a gzip stream's end: S5's [icrc32_upd] against RT's [upd_check] at flags
    other than 0 ([crc32_z]), on the [n = put] bytes written this call, from any incoming check value. *)
Lemma check_slice_crc : forall c q n ck fl,
  arr_rel (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf c) (UB.Spec.PngModel.Inflate.o_buf
    (UB.Spec.PngModel.Inflate.q_ob q)) 0 n -> n = UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q) -> 0
    <= n ->
  (forall i, 0 <= i < n -> 0 <= UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q) i < 256) -> fl <> 0 ->
  ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd ck (arr_slice (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_outbuf
    c) (n - n) n)
  = UB.Spec.PngModel.Inflate.upd_check fl ck (UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q)
    (UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q) - n) n).
Proof.
  intros c q n ck fl Hrel Hn Hn0 Hob Hfl.
  unfold UB.Spec.PngModel.Inflate.upd_check. rewrite (proj2 (Z.eqb_neq _ _) Hfl). cbv beta iota.
  rewrite <- Hn, Z.sub_diag. unfold UB.Spec.PngModel.Inflate.ob_slice.
  rewrite (arr_rel_slice _ _ 0 n 0 n Hrel) by lia.
  unfold ubsan_halts.ZlibSpec.zmodel.InflateState.icrc32_upd, Checksum.crc32_z. cbv beta iota.
  apply BrCrc.br_crc32_upd.
  intros x Hx. apply in_map_iff in Hx. destruct Hx as (k & <- & Hk). apply in_seq in Hk.
  apply Hob. lia.
Qed.

End RtBudS.
Ltac gz_post_tac r Hin Hto :=
  unfold ifin, ifin_out, icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in *;
  cbv zeta in *; cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  clear_wrapcl;
  fields_cbn;
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret];
  autorewrite with s5ir_out;
  rt_cbn; rewrite ?Hin, ?Hto, ?Z.add_0_l;
  try (rewrite (wrap64_id (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)) by lia);
  conjs;
  clear_wrapcl;
  try solve [ assumption | reflexivity | lia | (left; split; solve [assumption | reflexivity | lia]) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** CHECK at a gzip stream's end (wrap 6): the CRC-32 trailer against the output's CRC-32 (the check value is
    whatever HCRC and this call made it, the same on both sides), then LENGTH reads ISIZE against [total] (the
    flags are set), then DONE. *)
Lemma arm_CHECK_gz_ok_x : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_CHECK ->
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 6 \/
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7 /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <> 0)) ->
  (forall i, 0 <= i < ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)
    -> 0 <= UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q) i < 256) ->
  step_ok (InflateArmsU.arm_CHECK w) (UB.Spec.PngModel.Inflate.inf_CHECK q).
Proof.
  intros w q [Hc _] Hm Hgzw Hob.
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _).
  destruct (icore_gz_flags _ _ Hc Hgzw) as (Hfl6 & Efl & Eck).
  (* I3a stage 3: wrap 6 or 7 read alike here: nonzero, with the check bit *)
  assert (HW0 : (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =? 0)
    = false)
    by (destruct Hgzw as [E | (E & _)]; rewrite E; reflexivity).
  assert (HW4 : (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    w)) 4 =? 0) = false)
    by (destruct Hgzw as [E | (E & _)]; rewrite E; reflexivity).
  clear Hgzw.
  destruct w as [s c r]. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in Hob, Hwr, Hfl6, Efl, Eck, HW0, HW4.
  unfold UB.Spec.PngModel.Inflate.inf_CHECK. cbv zeta. rewrite Hwr, Efl, Eck, HW0. cbv beta iota.
  (* NEEDBITS(32); its input-exhaustion leave keeps [q_ret = Z_OK] *)
  destruct (UB.Spec.PngModel.Inflate.inf_nb 32 (UB.Spec.PngModel.Inflate.q_br q)) as [b|b] eqn:Hnb;
    [| cbn [step_ok UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.qset_br]; rewrite Hret; intros H; exfalso;
      exact (ok_ne_end H)].
  destruct (needbits_sim _ _ b 32 Hb ltac:(lia) Hnb) as (E1 & Hb1 & H32 & Hin1 & Hsum1).
  rewrite wbr_mkW in E1, Hb1.
  unfold InflateArmsU.arm_CHECK.
  s5run.
  rewrite HW0. change (negb false) with true. cbv beta iota.
  s5run.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  s5run.
  (* facts read off icore *)
  pose proof Hc as Hc'.
  unfold icore, iw_rel, ist_core_rel, hdr_rel, zstrm_rel in Hc'. cbv zeta in Hc'.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in Hc'.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Ht0 : ubsan_halts.ZlibSpec.zmodel.InflateState.is_total s = 0) by assumption.
  assert (Ht1 : UB.Spec.PngModel.Inflate.h_total (UB.Spec.PngModel.Inflate.s_hdr (UB.Spec.PngModel.Inflate.q_st q)) = 0)
    by congruence.
  assert (Hto : ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c = 0) by assumption.
  (* [out - left] is [put] on both sides *)
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
  assert (Hout : (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r - ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    r) = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) by (rewrite ?wrap32_id; lia).
  assert (Hwr2 : UB.Spec.PngModel.Inflate.q_out q - UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) by lia.
  rewrite Hout, Hwr2.
  autorewrite with s5i_total.
  rewrite ?HW4. change (negb false) with true. cbn [andb].
  pose proof (proj2 (Z.eqb_neq _ _) Hfl6) as Hf0.
  destruct (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r =? 0) eqn:Hp0; cbn [negb].
  2:{
    (* bytes were written: fold them into the CRC-32 *)
    rewrite ab_assoc. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
      ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
    s5run.
    rt_cbn.
    autorewrite with s5ic_total_out s5ir_out s5i_check s5i_total.
    cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
    unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes. autorewrite with s5i_total. rewrite ?Hf0. cbn
      [negb]. cbv beta iota.
    rewrite (check_slice_crc c q (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s) (ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s)) by
      (assumption || lia).
    remember (UB.Spec.PngModel.Inflate.upd_check (ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags s)
      (ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s)
                (UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob q) (UB.Spec.PngModel.Inflate.o_put
                  (UB.Spec.PngModel.Inflate.q_ob q) - ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r))) as ck eqn:Eck2.
    (* the compare; a mismatch goes to BAD *)
    autorewrite with s5i_check s5i_total. rewrite ?Hf0. cbn [negb]. cbv beta iota.
    rewrite ?HW4. change (negb false) with true. cbn [andb].
    destruct (ZBitsIn.br_hold b =? ck) eqn:Hcmp; cbn [negb];
      [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
    s5run.
    rewrite initbits_out_setbr.
    (* LENGTH: ISIZE *)
    unfold InflateArmsU.arm_LENGTH. s5run. autorewrite with s5i_mode s5i_check s5i_total. rewrite ?HW0, ?Hf0.
    cbn [negb andb]. cbv beta iota.
    unfold UB.Spec.PngModel.Inflate.inf_LENGTH. cbv zeta. rt_cbn. rewrite ?Hwr, ?Efl, ?Hf0, ?HW0.
    cbn [negb andb]. cbv beta iota.
    destruct (UB.Spec.PngModel.Inflate.inf_nb 32 (ZBitsIn.br_initbits b)) as [b2|b2] eqn:Hnb2;
      [| cbn [step_ok]; rt_cbn; rewrite Hret; intros Hlv; exfalso; exact (ok_ne_end Hlv)].
    pose proof (brel_c _ s _ (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_adler
      (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_total_out c (wrap64
      (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)))
      ck)
                  _ _ ltac:(autorewrite with s5ic_adler s5ic_total_out; reflexivity)
                  (brel_init_r _ s _ _ (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out r
                    (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)) _ Hb1)) as Hbi.
    s5run. rewrite (ab_nb _ _ _ _ _ 32 Hbi ltac:(lia) Hnb2). rewrite setbr_setbr.
    destruct (needbits_sim _ _ b2 32 Hbi ltac:(lia) Hnb2) as (_ & Hb2 & _ & Hin2 & Hsum2).
    rewrite wbr_mkW, setbr_setbr in Hb2.
    s5run. rewrite hold_setbr. autorewrite with s5i_mode s5i_check s5i_total. rewrite ?Ht0, ?Ht1.
    rewrite !Z.add_0_l, (wrap64_id (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)) by lia.
    rewrite ?HW4. change (negb false) with true. cbn [andb].
    destruct (ZBitsIn.br_hold b2 =? Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) 4294967295) eqn:Hlen; cbn
      [negb];
      [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
    s5run. rewrite initbits_setbr.
    unfold InflateArmsU.arm_DONE. s5run.
    unfold UB.Spec.PngModel.Inflate.inf_DONE. cbn [step_ok]. intros _. eexists. split; [reflexivity|].
    cbn [ZBitsIn.br_initbits ZBitsIn.br_in ZBitsIn.br_next ZBitsIn.br_have] in Hin2, Hsum2.
    destruct (brel_rng _ _ Hb2) as (Hbr2 & Hhr2 & Hn2 & Hv2 & Hnv2).
    assert (Hin3 : ZBitsIn.br_in b2 = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q)) by congruence.
    gz_post_tac r Hin3 Hto.
  }
  (* nothing written: the check value stays *)
  s5run. rt_cbn. rewrite ?Efl, ?Eck.
  autorewrite with s5ir_out s5i_total.
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
  rewrite ?Hf0. cbn [negb]. cbv beta iota.
  rewrite ?HW4. change (negb false) with true. cbn [andb].
  destruct (ZBitsIn.br_hold b =? ubsan_halts.ZlibSpec.zmodel.InflateState.is_check s) eqn:Hcmp; cbn [negb];
    [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
  s5run.
  rewrite initbits_out_setbr.
  unfold InflateArmsU.arm_LENGTH. s5run. autorewrite with s5i_mode s5i_total. rewrite ?HW0, ?Hf0.
  cbn [negb andb]. cbv beta iota.
  unfold UB.Spec.PngModel.Inflate.inf_LENGTH. cbv zeta. rt_cbn. rewrite ?Hwr, ?Efl, ?Hf0, ?HW0.
  cbn [negb andb]. cbv beta iota.
  destruct (UB.Spec.PngModel.Inflate.inf_nb 32 (ZBitsIn.br_initbits b)) as [b2|b2] eqn:Hnb2;
    [| cbn [step_ok]; rt_cbn; rewrite Hret; intros Hlv; exfalso; exact (ok_ne_end Hlv)].
  pose proof (brel_c _ s _ (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_total_out c (wrap64
    (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_total_out c + ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)))
                _ _ ltac:(autorewrite with s5ic_total_out; reflexivity)
                (brel_init_r _ s _ _ (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_out r
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left r)) _ Hb1)) as Hbi.
  s5run. rewrite (ab_nb _ _ _ _ _ 32 Hbi ltac:(lia) Hnb2). rewrite setbr_setbr.
  destruct (needbits_sim _ _ b2 32 Hbi ltac:(lia) Hnb2) as (_ & Hb2 & _ & Hin2 & Hsum2).
  rewrite wbr_mkW, setbr_setbr in Hb2.
  s5run. rewrite hold_setbr. autorewrite with s5i_mode s5i_total. rewrite ?Ht0, ?Ht1.
  rewrite !Z.add_0_l, (wrap64_id (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)) by lia.
  rewrite ?HW4. change (negb false) with true. cbn [andb].
  destruct (ZBitsIn.br_hold b2 =? Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) 4294967295) eqn:Hlen; cbn
    [negb];
    [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
  s5run. rewrite initbits_setbr.
  unfold InflateArmsU.arm_DONE. s5run.
  unfold UB.Spec.PngModel.Inflate.inf_DONE. cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  cbn [ZBitsIn.br_initbits ZBitsIn.br_in ZBitsIn.br_next ZBitsIn.br_have] in Hin2, Hsum2.
  destruct (brel_rng _ _ Hb2) as (Hbr2 & Hhr2 & Hn2 & Hv2 & Hnv2).
  assert (Hin3 : ZBitsIn.br_in b2 = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q)) by congruence.
  gz_post_tac r Hin3 Hto.
Qed.

(* ------------------------------------------------------------------------- *)
(* The trip                                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The raw end (I3a stage 2, pc-inflate           )                          *)
(* ------------------------------------------------------------------------- *)

(** After CHECK and LENGTH at wrap 0: no trailer is read and nothing is counted, so [out] is still the entry
             and [total_out] 0 ([ifin_out]'s second disjunct). *)
Lemma check_post_raw : forall s c r q,
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW s c r) q ->
  ifin (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode s ubsan_halts.ZlibSpec.zmodel.InflateState.LENGTH)
    ubsan_halts.ZlibSpec.zmodel.InflateState.DONE) c (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_ret r
    Z_STREAM_END))
       (UB.Spec.PngModel.Inflate.qset_ret (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qmode q
         UB.Spec.PngModel.Inflate.M_LENGTH) UB.Spec.PngModel.Inflate.M_DONE) Base.Z_STREAM_END).
Proof.
  intros s c r q Hc.
  unfold ifin, ifin_out, icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in *.
  cbv zeta in *. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  autorewrite with s5i_mode s5ir_ret.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
  rt_cbn.
  conjs.
  all: clear_wrapcl.
  all: try solve [ assumption | reflexivity | lia | (right; split; solve [assumption | reflexivity | lia]) ].
Qed.

(** CHECK at a raw stream's end (wrap 0): no trailer on either side; LENGTH reads nothing (wrap 0), then DONE. *)
Lemma arm_CHECK_raw_ok : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_CHECK ->
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 0 ->
  step_ok (InflateArmsU.arm_CHECK w) (UB.Spec.PngModel.Inflate.inf_CHECK q).
Proof.
  intros w q Hi Hm Hw0. pose proof Hi as [Hc _].
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _).
  destruct w as [s c r]. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in Hw0, Hwr, Hc.
  unfold UB.Spec.PngModel.Inflate.inf_CHECK. cbv zeta. rewrite Hwr, Hw0. change (0 =? 0) with true. cbv beta iota.
  unfold UB.Spec.PngModel.Inflate.inf_LENGTH. rt_cbn. rewrite Hwr, Hw0. change (negb (0 =? 0)) with false. cbn [andb].
    cbv beta iota.
  unfold UB.Spec.PngModel.Inflate.inf_DONE.
  unfold InflateArmsU.arm_CHECK. s5run. rewrite Hw0. change (negb (0 =? 0)) with false. cbv beta iota. s5run.
  unfold InflateArmsU.arm_LENGTH. s5run. autorewrite with s5i_mode. rewrite Hw0. change (negb (0 =? 0)) with false.
  cbn [andb]. cbv beta iota. s5run.
  unfold InflateArmsU.arm_DONE. s5run. rewrite aleave_mkW.
  cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  apply check_post_raw. exact Hc.
Qed.

(** The zlib trailer: wrap 5, or (I3a stage 3, pc-inflate           ) auto-detect's wrap 7 on a zlib stream (flags
    0); the two read alike here (nonzero, with the check bit). *)
Lemma arm_CHECK_zl_ok_x : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_CHECK ->
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 5 \/
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7 /\
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 0)) ->
  (forall i, 0 <= i < ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)
    -> 0 <= UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q) i < 256) ->
  step_ok (InflateArmsU.arm_CHECK w) (UB.Spec.PngModel.Inflate.inf_CHECK q).
Proof.
  intros w q Hi Hm Hswr Hob. pose proof Hi as [Hc _].
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _).
  assert (HW0 : (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =? 0)
    = false)
    by (destruct Hswr as [E | (E & _)]; rewrite E; reflexivity).
  assert (HW4 : (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    w)) 4 =? 0) = false)
    by (destruct Hswr as [E | (E & _)]; rewrite E; reflexivity).
  destruct w as [s c r]. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in Hswr, Hob, Hwr, HW0, HW4.
  unfold UB.Spec.PngModel.Inflate.inf_CHECK. cbv zeta. rewrite Hwr, HW0. cbv beta iota.
  (* NEEDBITS(32); its input-exhaustion leave keeps [q_ret = Z_OK] *)
  destruct (UB.Spec.PngModel.Inflate.inf_nb 32 (UB.Spec.PngModel.Inflate.q_br q)) as [b|b] eqn:Hnb;
    [| cbn [step_ok UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.qset_br]; rewrite Hret; intros H; exfalso;
      exact (ok_ne_end H)].
  destruct (needbits_sim _ _ b 32 Hb ltac:(lia) Hnb) as (E1 & Hb1 & H32 & Hin1 & Hsum1).
  rewrite wbr_mkW in E1.
  unfold InflateArmsU.arm_CHECK.
  s5run.
  rewrite HW0. change (negb false) with true. cbv beta iota.
  s5run.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  s5run.
  (* facts read off icore *)
  pose proof Hc as Hc'.
  unfold icore, iw_rel, ist_core_rel, hdr_rel, zstrm_rel in Hc'. cbv zeta in Hc'.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r] in Hc'.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  destruct (icore_past_head _ _ Hc ltac:(rewrite Hm; discriminate) Hswr) as (Hfl & Hck & Hrfl & Hrck).
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s] in Hfl, Hck.
  (* [out - left] is [put] on both sides *)
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
  assert (Hout : (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out r - ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    r) = ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) by (rewrite ?wrap32_id; lia).
  assert (Hwr2 : UB.Spec.PngModel.Inflate.q_out q - UB.Spec.PngModel.Inflate.o_left (UB.Spec.PngModel.Inflate.q_ob q) =
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) by lia.
  rewrite Hout, Hwr2.
  autorewrite with s5i_total. rewrite ?Hfl, ?Hck, ?Hrfl, ?Hrck, ?HW4.
  change (negb false) with true. cbn [andb].
  destruct (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r =? 0) eqn:Hp0; cbn [negb].
  2:{
    (* bytes were written: fold them into the check value *)
    rewrite ab_assoc. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
      ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
    s5run.
    rt_cbn.
    autorewrite with s5ic_total_out s5ir_out s5i_check s5i_total.
    cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
    unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.UPDATE_CHECK_bytes. autorewrite with s5i_total. rewrite Hfl, ?HW4.
    change (negb (0 =? 0)) with false. change (0 =? 0) with true. cbv beta iota.
    rewrite (check_slice_eq c q (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)) by (assumption || lia).
    remember (UB.Spec.PngModel.Inflate.upd_check 0 1 (UB.Spec.PngModel.Inflate.ob_slice (UB.Spec.PngModel.Inflate.q_ob
      q) (UB.Spec.PngModel.Inflate.o_put (UB.Spec.PngModel.Inflate.q_ob q) -
      ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put r)))
      as ck eqn:Eck.
    (* the compare; a mismatch goes to BAD *)
    rewrite zswap_eq, ?HW4. change (negb false) with true. cbn [andb].
    destruct (UB.Spec.PngModel.Inflate.zswap32 (ZBitsIn.br_hold b) =? ck) eqn:Hcmp; cbn [negb];
      [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
    s5run.
    rewrite s5_length_done by (autorewrite with s5i_mode s5i_check s5i_total; exact Hfl).
    rewrite rt_length_done by (rt_cbn; exact Hrfl).
    unfold UB.Spec.PngModel.Inflate.inf_DONE. cbn [step_ok]. intros _. eexists. split; [reflexivity|].
    apply check_post_u; assumption.
  }
  (* nothing written: the check value stays 1 *)
  s5run. rt_cbn.
  autorewrite with s5ir_out s5i_total.
  cbn [setbr ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next ubsan_halts.ZlibSpec.zmodel.InflateState.ir_have
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put ubsan_halts.ZlibSpec.zmodel.InflateState.ir_left
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_hold ubsan_halts.ZlibSpec.zmodel.InflateState.ir_bits
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_in ubsan_halts.ZlibSpec.zmodel.InflateState.ir_out
    ubsan_halts.ZlibSpec.zmodel.InflateState.ir_ret].
  rewrite Hfl, Hck, Hrck, ?HW4.
  change (negb (0 =? 0)) with false. change (0 =? 0) with true. cbv beta iota.
  rewrite zswap_eq, ?HW4. change (negb false) with true. cbn [andb].
  destruct (UB.Spec.PngModel.Inflate.zswap32 (ZBitsIn.br_hold b) =? 1) eqn:Hcmp; cbn [negb];
    [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
  s5run.
  rewrite s5_length_done by (autorewrite with s5i_mode s5i_total; exact Hfl).
  rewrite rt_length_done by (rt_cbn; exact Hrfl).
  unfold UB.Spec.PngModel.Inflate.inf_DONE. cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  apply check_post_n; assumption.
Qed.

(** [arm_CHECK_ok] plus the hypothesis that the written output is bytes (         H1): by the wrap, and at
    auto-detect (wrap 7) by the flags the header left (0 for zlib). *)
Lemma arm_CHECK_ok_x : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_CHECK ->
  (forall i, 0 <= i < ubsan_halts.ZlibSpec.zmodel.InflateState.ir_put (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)
    -> 0 <= UB.Spec.PngModel.Inflate.o_buf (UB.Spec.PngModel.Inflate.q_ob q) i < 256) ->
  step_ok (InflateArmsU.arm_CHECK w) (UB.Spec.PngModel.Inflate.inf_CHECK q).
Proof.
  intros w q Hi Hm Hob. pose proof Hi as [Hc _].
  destruct (icore_hd _ _ Hc) as (_ & _ & _ & _ & Hswr & _).
  destruct Hswr as [Hswr0 | [Hswr5 | [Hswr6 | Hswr7]]].
  - exact (arm_CHECK_raw_ok w q Hi Hm Hswr0).
  - exact (arm_CHECK_zl_ok_x w q Hi Hm (or_introl Hswr5) Hob).
  - exact (arm_CHECK_gz_ok_x w q Hi Hm (or_introl Hswr6) Hob).
  - destruct (Z.eq_dec (ubsan_halts.ZlibSpec.zmodel.InflateState.is_flags (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    w)) 0) as [F0|F0].
    + exact (arm_CHECK_zl_ok_x w q Hi Hm (or_intror (conj Hswr7 F0)) Hob).
    + exact (arm_CHECK_gz_ok_x w q Hi Hm (or_intror (conj Hswr7 F0)) Hob).
Qed.

(** [icore] now carries the bytes fact (RT's output buffer holds bytes at every index). *)
Lemma arm_CHECK_ok : forall w q,
  inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_CHECK ->
  step_ok (InflateArmsU.arm_CHECK w) (UB.Spec.PngModel.Inflate.inf_CHECK q).
Proof.
  intros w q Hi Hm. apply arm_CHECK_ok_x; [exact Hi | exact Hm |].
  intros i _. pose proof (proj1 Hi) as Hc. unfold icore in Hc. cbv zeta in Hc.
  repeat match type of Hc with _ /\ (_ /\ _) => apply proj2 in Hc end. exact (proj2 Hc i).
Qed.

End RtBudS.
