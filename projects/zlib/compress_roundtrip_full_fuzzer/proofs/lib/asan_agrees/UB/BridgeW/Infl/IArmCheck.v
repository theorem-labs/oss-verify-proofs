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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require InflateArms.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require ZBitsIn.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Checksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees Require GtAdlerChunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import IRelArr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IRelInfl.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require S5IFields BrAdler BrCrc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IBits.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IArmHeadKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.BridgeW.Infl.IGzKit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
(* kitfix4 alias stage: Module IAU := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU expanded *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.
(* I3a stage 3 (pc-inflate           ): a guard, so that a slow tactic names its line (600, the fleet's raised value) *)

(* ------------------------------------------------------------------------- *)
(* Values                                                                    *)
(* ------------------------------------------------------------------------- *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.RtBud.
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
Lemma zswap_eq : forall x, IS.ZSWAP32 x = RI.zswap32 x.
Proof.
  intros x. unfold IS.ZSWAP32, RI.zswap32.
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
  arr_rel (IS.ic_outbuf c) (RI.o_buf (RI.q_ob q)) 0 n -> n = RI.o_put (RI.q_ob q) -> 0 <= n ->
  (forall i, 0 <= i < n -> 0 <= RI.o_buf (RI.q_ob q) i < 256) ->
  IS.iadler32_upd 1 (arr_slice (IS.ic_outbuf c) (n - n) n)
  = RI.upd_check 0 1 (RI.ob_slice (RI.q_ob q) (RI.o_put (RI.q_ob q) - n) n).
Proof.
  intros c q n Hrel Hn Hn0 Hob.
  unfold RI.upd_check. change (0 =? 0) with true. cbv beta iota.
  rewrite <- Hn, Z.sub_diag. unfold RI.ob_slice.
  rewrite (arr_rel_slice _ _ 0 n 0 n Hrel) by lia.
  apply BrAdler.br_iadler32_upd; [exact adwf1|].
  intros x Hx. apply in_map_iff in Hx. destruct Hx as (k & <- & Hk). apply in_seq in Hk.
  apply Hob. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* LENGTH (no body for a zlib stream) and DONE                               *)
(* ------------------------------------------------------------------------- *)

Lemma s5_length_done : forall S C R, IS.is_flags S = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENGTH (IS.mkW S C R)
  = IS.ALeave (IS.mkW (IS.iset_mode S IS.DONE) C (IS.irset_ret R Z_STREAM_END)).
Proof.
  intros S C R Hf. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENGTH. s5run. rewrite Hf.
  change (negb (0 =? 0)) with false. rewrite andb_false_r. cbv beta iota.
  s5run. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DONE. s5run. reflexivity.
Qed.

Lemma rt_length_done : forall q, RI.h_flags (RI.s_hdr (RI.q_st q)) = 0 ->
  RI.inf_LENGTH q = RI.inf_DONE (RI.qmode q RI.M_DONE).
Proof.
  intros q Hf. unfold RI.inf_LENGTH. cbv zeta. rewrite Hf.
  change (negb (0 =? 0)) with false. rewrite andb_false_r. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The state the trip leaves in                                              *)
(* ------------------------------------------------------------------------- *)

End RtBudS.
Ltac check_post_tac s c r Hb1 Hin1 :=
  destruct (brel_rng _ _ Hb1) as (Hbr1 & Hhr1 & Hn1 & Hv1 & Hnv1);
  unfold ifin, ifin_out, icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in *;
  cbv zeta in *; cbn [IS.w_s IS.w_c IS.w_r] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  clear_wrapcl;
  autorewrite with s5i_mode s5i_check s5i_total s5ic_adler s5ic_total_out s5ir_ret s5ir_bits s5ir_hold
                   s5ir_out;
  cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret];
  rt_cbn; rewrite ?Hin1;
  match goal with
  | Ht : IS.is_total s = 0, Hto : IS.ic_total_out c = 0 |- _ => rewrite Ht, Hto
  end;
  rewrite !Z.add_0_l, (wrap64_id (IS.ir_put r)) by lia;
  conjs;
  (* I3a stage 3: ifin reads no frame clause and no wrap; dropping them keeps lia's case split small *)
  clear_wrapcl;
  try solve [ assumption | reflexivity | lia | (left; split; solve [assumption | reflexivity | lia]) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** After LENGTH and DONE, when CHECK folded output into the check value. *)
Lemma check_post_u : forall s c r q b ck,
  icore (IS.mkW s c r) q -> brel (wbr (IS.mkW s c r) b) b ->
  RB.br_in b = RB.br_in (RI.q_br q) ->
  RB.br_next b + RB.br_have b = RB.br_next (RI.q_br q) + RB.br_have (RI.q_br q) ->
  ifin (IS.mkW (IS.iset_mode (IS.iset_mode (IS.iset_check
                   (IS.iset_total s (wrap64 (IS.is_total s + IS.ir_put r))) ck) IS.LENGTH) IS.DONE)
               (IS.icset_adler (IS.icset_total_out c (wrap64 (IS.ic_total_out c + IS.ir_put r))) ck)
               (IS.irset_ret (IS.irset_bits (IS.irset_hold
                   (IS.irset_out (IS.irset_out (setbr r b) (IS.ir_put r)) (IS.ir_left r)) 0) 0) Z_STREAM_END))
       (RI.qset_ret (RI.qmode (RI.qmode (RI.qset_br (RI.qset_out (RI.qcheck
           (RI.qset_st (RI.qset_z (RI.qset_br q b) (RI.zset_tout (RI.q_z q) (RI.z_tout (RI.q_z q) + IS.ir_put r)))
                       (RI.set_total (RI.q_st q) (RI.h_total (RI.s_hdr (RI.q_st q)) + IS.ir_put r))) ck)
           (RI.o_left (RI.q_ob q))) (RB.br_initbits b)) RI.M_LENGTH) RI.M_DONE) RBa.Z_STREAM_END).
Proof. intros s c r q b ck Hc Hb1 Hin1 Hsum1. check_post_tac s c r Hb1 Hin1. Qed.

(** The same when nothing was written ([put = 0]): the check value is not touched. *)
Lemma check_post_n : forall s c r q b,
  icore (IS.mkW s c r) q -> brel (wbr (IS.mkW s c r) b) b ->
  RB.br_in b = RB.br_in (RI.q_br q) ->
  RB.br_next b + RB.br_have b = RB.br_next (RI.q_br q) + RB.br_have (RI.q_br q) ->
  ifin (IS.mkW (IS.iset_mode (IS.iset_mode
                   (IS.iset_total s (wrap64 (IS.is_total s + IS.ir_put r))) IS.LENGTH) IS.DONE)
               (IS.icset_total_out c (wrap64 (IS.ic_total_out c + IS.ir_put r)))
               (IS.irset_ret (IS.irset_bits (IS.irset_hold
                   (IS.irset_out (IS.irset_out (setbr r b) (IS.ir_put r)) (IS.ir_left r)) 0) 0) Z_STREAM_END))
       (RI.qset_ret (RI.qmode (RI.qmode (RI.qset_br (RI.qset_out
           (RI.qset_st (RI.qset_z (RI.qset_br q b) (RI.zset_tout (RI.q_z q) (RI.z_tout (RI.q_z q) + IS.ir_put r)))
                       (RI.set_total (RI.q_st q) (RI.h_total (RI.s_hdr (RI.q_st q)) + IS.ir_put r)))
           (RI.o_left (RI.q_ob q))) (RB.br_initbits b)) RI.M_LENGTH) RI.M_DONE) RBa.Z_STREAM_END).
Proof. intros s c r q b Hc Hb1 Hin1 Hsum1. check_post_tac s c r Hb1 Hin1. Qed.

(* ------------------------------------------------------------------------- *)
(* The gzip trailer (       , R2 B1)                                         *)
(* ------------------------------------------------------------------------- *)

(** The output CRC-32 CHECK folds in at a gzip stream's end: S5's [icrc32_upd] against RT's [upd_check] at flags
    other than 0 ([crc32_z]), on the [n = put] bytes written this call, from any incoming check value. *)
Lemma check_slice_crc : forall c q n ck fl,
  arr_rel (IS.ic_outbuf c) (RI.o_buf (RI.q_ob q)) 0 n -> n = RI.o_put (RI.q_ob q) -> 0 <= n ->
  (forall i, 0 <= i < n -> 0 <= RI.o_buf (RI.q_ob q) i < 256) -> fl <> 0 ->
  IS.icrc32_upd ck (arr_slice (IS.ic_outbuf c) (n - n) n)
  = RI.upd_check fl ck (RI.ob_slice (RI.q_ob q) (RI.o_put (RI.q_ob q) - n) n).
Proof.
  intros c q n ck fl Hrel Hn Hn0 Hob Hfl.
  unfold RI.upd_check. rewrite (proj2 (Z.eqb_neq _ _) Hfl). cbv beta iota.
  rewrite <- Hn, Z.sub_diag. unfold RI.ob_slice.
  rewrite (arr_rel_slice _ _ 0 n 0 n Hrel) by lia.
  unfold IS.icrc32_upd, Checksum.crc32_z. cbv beta iota.
  apply BrCrc.br_crc32_upd.
  intros x Hx. apply in_map_iff in Hx. destruct Hx as (k & <- & Hk). apply in_seq in Hk.
  apply Hob. lia.
Qed.

End RtBudS.
Ltac gz_post_tac r Hin Hto :=
  unfold ifin, ifin_out, icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in *;
  cbv zeta in *; cbn [IS.w_s IS.w_c IS.w_r] in *;
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  clear_wrapcl;
  autorewrite with s5i_mode s5i_check s5i_total s5ic_adler s5ic_total_out s5ir_ret s5ir_bits s5ir_hold
                   s5ir_out;
  cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret];
  autorewrite with s5ir_out;
  rt_cbn; rewrite ?Hin, ?Hto, ?Z.add_0_l;
  try (rewrite (wrap64_id (IS.ir_put r)) by lia);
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
  inv w q -> RI.q_mode q = RI.M_CHECK ->
  (IS.is_wrap (IS.w_s w) = 6 \/ (IS.is_wrap (IS.w_s w) = 7 /\ IS.is_flags (IS.w_s w) <> 0)) ->
  (forall i, 0 <= i < IS.ir_put (IS.w_r w) -> 0 <= RI.o_buf (RI.q_ob q) i < 256) ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK w) (RI.inf_CHECK q).
Proof.
  intros w q [Hc _] Hm Hgzw Hob.
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _).
  destruct (icore_gz_flags _ _ Hc Hgzw) as (Hfl6 & Efl & Eck).
  (* I3a stage 3: wrap 6 or 7 read alike here: nonzero, with the check bit *)
  assert (HW0 : (IS.is_wrap (IS.w_s w) =? 0) = false)
    by (destruct Hgzw as [E | (E & _)]; rewrite E; reflexivity).
  assert (HW4 : (Z.land (IS.is_wrap (IS.w_s w)) 4 =? 0) = false)
    by (destruct Hgzw as [E | (E & _)]; rewrite E; reflexivity).
  clear Hgzw.
  destruct w as [s c r]. cbn [IS.w_s IS.w_c IS.w_r] in Hob, Hwr, Hfl6, Efl, Eck, HW0, HW4.
  unfold RI.inf_CHECK. cbv zeta. rewrite Hwr, Efl, Eck, HW0. cbv beta iota.
  (* NEEDBITS(32); its input-exhaustion leave keeps [q_ret = Z_OK] *)
  destruct (RI.inf_nb 32 (RI.q_br q)) as [b|b] eqn:Hnb;
    [| cbn [step_ok RI.q_ret RI.qset_br]; rewrite Hret; intros H; exfalso; exact (ok_ne_end H)].
  destruct (needbits_sim _ _ b 32 Hb ltac:(lia) Hnb) as (E1 & Hb1 & H32 & Hin1 & Hsum1).
  rewrite wbr_mkW in E1, Hb1.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK.
  s5run.
  rewrite HW0. change (negb false) with true. cbv beta iota.
  s5run.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  s5run.
  (* facts read off icore *)
  pose proof Hc as Hc'.
  unfold icore, iw_rel, ist_core_rel, hdr_rel, zstrm_rel in Hc'. cbv zeta in Hc'.
  cbn [IS.w_s IS.w_c IS.w_r] in Hc'.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Ht0 : IS.is_total s = 0) by assumption.
  assert (Ht1 : RI.h_total (RI.s_hdr (RI.q_st q)) = 0) by congruence.
  assert (Hto : IS.ic_total_out c = 0) by assumption.
  (* [out - left] is [put] on both sides *)
  cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret].
  assert (Hout : (IS.ir_out r - IS.ir_left r) = IS.ir_put r) by (rewrite ?wrap32_id; lia).
  assert (Hwr2 : RI.q_out q - RI.o_left (RI.q_ob q) = IS.ir_put r) by lia.
  rewrite Hout, Hwr2.
  autorewrite with s5i_total.
  rewrite ?HW4. change (negb false) with true. cbn [andb].
  pose proof (proj2 (Z.eqb_neq _ _) Hfl6) as Hf0.
  destruct (IS.ir_put r =? 0) eqn:Hp0; cbn [negb].
  2:{
    (* bytes were written: fold them into the CRC-32 *)
    rewrite ab_assoc. cbn [IS.abind IS.w_c IS.w_r].
    s5run.
    rt_cbn.
    autorewrite with s5ic_total_out s5ir_out s5i_check s5i_total.
    cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret].
    unfold IA.UPDATE_CHECK_bytes. autorewrite with s5i_total. rewrite ?Hf0. cbn [negb]. cbv beta iota.
    rewrite (check_slice_crc c q (IS.ir_put r) (IS.is_check s) (IS.is_flags s)) by (assumption || lia).
    remember (RI.upd_check (IS.is_flags s) (IS.is_check s)
                (RI.ob_slice (RI.q_ob q) (RI.o_put (RI.q_ob q) - IS.ir_put r) (IS.ir_put r))) as ck eqn:Eck2.
    (* the compare; a mismatch goes to BAD *)
    autorewrite with s5i_check s5i_total. rewrite ?Hf0. cbn [negb]. cbv beta iota.
    rewrite ?HW4. change (negb false) with true. cbn [andb].
    destruct (RB.br_hold b =? ck) eqn:Hcmp; cbn [negb];
      [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
    s5run.
    rewrite initbits_out_setbr.
    (* LENGTH: ISIZE *)
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENGTH. s5run. autorewrite with s5i_mode s5i_check s5i_total. rewrite ?HW0, ?Hf0.
    cbn [negb andb]. cbv beta iota.
    unfold RI.inf_LENGTH. cbv zeta. rt_cbn. rewrite ?Hwr, ?Efl, ?Hf0, ?HW0.
    cbn [negb andb]. cbv beta iota.
    destruct (RI.inf_nb 32 (RB.br_initbits b)) as [b2|b2] eqn:Hnb2;
      [| cbn [step_ok]; rt_cbn; rewrite Hret; intros Hlv; exfalso; exact (ok_ne_end Hlv)].
    pose proof (brel_c _ s _ (IS.icset_adler (IS.icset_total_out c (wrap64 (IS.ic_total_out c + IS.ir_put r))) ck)
                  _ _ ltac:(autorewrite with s5ic_adler s5ic_total_out; reflexivity)
                  (brel_init_r _ s _ _ (IS.irset_out r (IS.ir_left r)) _ Hb1)) as Hbi.
    s5run. rewrite (ab_nb _ _ _ _ _ 32 Hbi ltac:(lia) Hnb2). rewrite setbr_setbr.
    destruct (needbits_sim _ _ b2 32 Hbi ltac:(lia) Hnb2) as (_ & Hb2 & _ & Hin2 & Hsum2).
    rewrite wbr_mkW, setbr_setbr in Hb2.
    s5run. rewrite hold_setbr. autorewrite with s5i_mode s5i_check s5i_total. rewrite ?Ht0, ?Ht1.
    rewrite !Z.add_0_l, (wrap64_id (IS.ir_put r)) by lia.
    rewrite ?HW4. change (negb false) with true. cbn [andb].
    destruct (RB.br_hold b2 =? Z.land (IS.ir_put r) 4294967295) eqn:Hlen; cbn [negb];
      [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
    s5run. rewrite initbits_setbr.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DONE. s5run.
    unfold RI.inf_DONE. cbn [step_ok]. intros _. eexists. split; [reflexivity|].
    cbn [RB.br_initbits RB.br_in RB.br_next RB.br_have] in Hin2, Hsum2.
    destruct (brel_rng _ _ Hb2) as (Hbr2 & Hhr2 & Hn2 & Hv2 & Hnv2).
    assert (Hin3 : RB.br_in b2 = RB.br_in (RI.q_br q)) by congruence.
    gz_post_tac r Hin3 Hto.
  }
  (* nothing written: the check value stays *)
  s5run. rt_cbn. rewrite ?Efl, ?Eck.
  autorewrite with s5ir_out s5i_total.
  cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret].
  rewrite ?Hf0. cbn [negb]. cbv beta iota.
  rewrite ?HW4. change (negb false) with true. cbn [andb].
  destruct (RB.br_hold b =? IS.is_check s) eqn:Hcmp; cbn [negb];
    [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
  s5run.
  rewrite initbits_out_setbr.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENGTH. s5run. autorewrite with s5i_mode s5i_total. rewrite ?HW0, ?Hf0.
  cbn [negb andb]. cbv beta iota.
  unfold RI.inf_LENGTH. cbv zeta. rt_cbn. rewrite ?Hwr, ?Efl, ?Hf0, ?HW0.
  cbn [negb andb]. cbv beta iota.
  destruct (RI.inf_nb 32 (RB.br_initbits b)) as [b2|b2] eqn:Hnb2;
    [| cbn [step_ok]; rt_cbn; rewrite Hret; intros Hlv; exfalso; exact (ok_ne_end Hlv)].
  pose proof (brel_c _ s _ (IS.icset_total_out c (wrap64 (IS.ic_total_out c + IS.ir_put r)))
                _ _ ltac:(autorewrite with s5ic_total_out; reflexivity)
                (brel_init_r _ s _ _ (IS.irset_out r (IS.ir_left r)) _ Hb1)) as Hbi.
  s5run. rewrite (ab_nb _ _ _ _ _ 32 Hbi ltac:(lia) Hnb2). rewrite setbr_setbr.
  destruct (needbits_sim _ _ b2 32 Hbi ltac:(lia) Hnb2) as (_ & Hb2 & _ & Hin2 & Hsum2).
  rewrite wbr_mkW, setbr_setbr in Hb2.
  s5run. rewrite hold_setbr. autorewrite with s5i_mode s5i_total. rewrite ?Ht0, ?Ht1.
  rewrite !Z.add_0_l, (wrap64_id (IS.ir_put r)) by lia.
  rewrite ?HW4. change (negb false) with true. cbn [andb].
  destruct (RB.br_hold b2 =? Z.land (IS.ir_put r) 4294967295) eqn:Hlen; cbn [negb];
    [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
  s5run. rewrite initbits_setbr.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DONE. s5run.
  unfold RI.inf_DONE. cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  cbn [RB.br_initbits RB.br_in RB.br_next RB.br_have] in Hin2, Hsum2.
  destruct (brel_rng _ _ Hb2) as (Hbr2 & Hhr2 & Hn2 & Hv2 & Hnv2).
  assert (Hin3 : RB.br_in b2 = RB.br_in (RI.q_br q)) by congruence.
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
  icore (IS.mkW s c r) q ->
  ifin (IS.mkW (IS.iset_mode (IS.iset_mode s IS.LENGTH) IS.DONE) c (IS.irset_ret r Z_STREAM_END))
       (RI.qset_ret (RI.qmode (RI.qmode q RI.M_LENGTH) RI.M_DONE) RBa.Z_STREAM_END).
Proof.
  intros s c r q Hc.
  unfold ifin, ifin_out, icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in *.
  cbv zeta in *. cbn [IS.w_s IS.w_c IS.w_r] in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  autorewrite with s5i_mode s5ir_ret.
  cbn [IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret].
  rt_cbn.
  conjs.
  all: clear_wrapcl.
  all: try solve [ assumption | reflexivity | lia | (right; split; solve [assumption | reflexivity | lia]) ].
Qed.

(** CHECK at a raw stream's end (wrap 0): no trailer on either side; LENGTH reads nothing (wrap 0), then DONE. *)
Lemma arm_CHECK_raw_ok : forall w q,
  inv w q -> RI.q_mode q = RI.M_CHECK -> IS.is_wrap (IS.w_s w) = 0 ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK w) (RI.inf_CHECK q).
Proof.
  intros w q Hi Hm Hw0. pose proof Hi as [Hc _].
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _).
  destruct w as [s c r]. cbn [IS.w_s IS.w_c IS.w_r] in Hw0, Hwr, Hc.
  unfold RI.inf_CHECK. cbv zeta. rewrite Hwr, Hw0. change (0 =? 0) with true. cbv beta iota.
  unfold RI.inf_LENGTH. rt_cbn. rewrite Hwr, Hw0. change (negb (0 =? 0)) with false. cbn [andb]. cbv beta iota.
  unfold RI.inf_DONE.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK. s5run. rewrite Hw0. change (negb (0 =? 0)) with false. cbv beta iota. s5run.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_LENGTH. s5run. autorewrite with s5i_mode. rewrite Hw0. change (negb (0 =? 0)) with false.
  cbn [andb]. cbv beta iota. s5run.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_DONE. s5run. rewrite aleave_mkW.
  cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  apply check_post_raw. exact Hc.
Qed.

(** The zlib trailer: wrap 5, or (I3a stage 3, pc-inflate           ) auto-detect's wrap 7 on a zlib stream (flags
    0); the two read alike here (nonzero, with the check bit). *)
Lemma arm_CHECK_zl_ok_x : forall w q,
  inv w q -> RI.q_mode q = RI.M_CHECK ->
  (IS.is_wrap (IS.w_s w) = 5 \/ (IS.is_wrap (IS.w_s w) = 7 /\ IS.is_flags (IS.w_s w) = 0)) ->
  (forall i, 0 <= i < IS.ir_put (IS.w_r w) -> 0 <= RI.o_buf (RI.q_ob q) i < 256) ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK w) (RI.inf_CHECK q).
Proof.
  intros w q Hi Hm Hswr Hob. pose proof Hi as [Hc _].
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _).
  assert (HW0 : (IS.is_wrap (IS.w_s w) =? 0) = false)
    by (destruct Hswr as [E | (E & _)]; rewrite E; reflexivity).
  assert (HW4 : (Z.land (IS.is_wrap (IS.w_s w)) 4 =? 0) = false)
    by (destruct Hswr as [E | (E & _)]; rewrite E; reflexivity).
  destruct w as [s c r]. cbn [IS.w_s IS.w_c IS.w_r] in Hswr, Hob, Hwr, HW0, HW4.
  unfold RI.inf_CHECK. cbv zeta. rewrite Hwr, HW0. cbv beta iota.
  (* NEEDBITS(32); its input-exhaustion leave keeps [q_ret = Z_OK] *)
  destruct (RI.inf_nb 32 (RI.q_br q)) as [b|b] eqn:Hnb;
    [| cbn [step_ok RI.q_ret RI.qset_br]; rewrite Hret; intros H; exfalso; exact (ok_ne_end H)].
  destruct (needbits_sim _ _ b 32 Hb ltac:(lia) Hnb) as (E1 & Hb1 & H32 & Hin1 & Hsum1).
  rewrite wbr_mkW in E1.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK.
  s5run.
  rewrite HW0. change (negb false) with true. cbv beta iota.
  s5run.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  s5run.
  (* facts read off icore *)
  pose proof Hc as Hc'.
  unfold icore, iw_rel, ist_core_rel, hdr_rel, zstrm_rel in Hc'. cbv zeta in Hc'.
  cbn [IS.w_s IS.w_c IS.w_r] in Hc'.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  destruct (icore_past_head _ _ Hc ltac:(rewrite Hm; discriminate) Hswr) as (Hfl & Hck & Hrfl & Hrck).
  cbn [IS.w_s] in Hfl, Hck.
  (* [out - left] is [put] on both sides *)
  cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret].
  assert (Hout : (IS.ir_out r - IS.ir_left r) = IS.ir_put r) by (rewrite ?wrap32_id; lia).
  assert (Hwr2 : RI.q_out q - RI.o_left (RI.q_ob q) = IS.ir_put r) by lia.
  rewrite Hout, Hwr2.
  autorewrite with s5i_total. rewrite ?Hfl, ?Hck, ?Hrfl, ?Hrck, ?HW4.
  change (negb false) with true. cbn [andb].
  destruct (IS.ir_put r =? 0) eqn:Hp0; cbn [negb].
  2:{
    (* bytes were written: fold them into the check value *)
    rewrite ab_assoc. cbn [IS.abind IS.w_c IS.w_r].
    s5run.
    rt_cbn.
    autorewrite with s5ic_total_out s5ir_out s5i_check s5i_total.
    cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret].
    unfold IA.UPDATE_CHECK_bytes. autorewrite with s5i_total. rewrite Hfl, ?HW4.
    change (negb (0 =? 0)) with false. change (0 =? 0) with true. cbv beta iota.
    rewrite (check_slice_eq c q (IS.ir_put r)) by (assumption || lia).
    remember (RI.upd_check 0 1 (RI.ob_slice (RI.q_ob q) (RI.o_put (RI.q_ob q) - IS.ir_put r) (IS.ir_put r)))
      as ck eqn:Eck.
    (* the compare; a mismatch goes to BAD *)
    rewrite zswap_eq, ?HW4. change (negb false) with true. cbn [andb].
    destruct (RI.zswap32 (RB.br_hold b) =? ck) eqn:Hcmp; cbn [negb];
      [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
    s5run.
    rewrite s5_length_done by (autorewrite with s5i_mode s5i_check s5i_total; exact Hfl).
    rewrite rt_length_done by (rt_cbn; exact Hrfl).
    unfold RI.inf_DONE. cbn [step_ok]. intros _. eexists. split; [reflexivity|].
    apply check_post_u; assumption.
  }
  (* nothing written: the check value stays 1 *)
  s5run. rt_cbn.
  autorewrite with s5ir_out s5i_total.
  cbn [setbr IS.ir_next IS.ir_have IS.ir_put IS.ir_left IS.ir_hold IS.ir_bits IS.ir_in IS.ir_out IS.ir_ret].
  rewrite Hfl, Hck, Hrck, ?HW4.
  change (negb (0 =? 0)) with false. change (0 =? 0) with true. cbv beta iota.
  rewrite zswap_eq, ?HW4. change (negb false) with true. cbn [andb].
  destruct (RI.zswap32 (RB.br_hold b) =? 1) eqn:Hcmp; cbn [negb];
    [| cbn [step_ok]; intros Hbad; exfalso; apply Hbad; reflexivity].
  s5run.
  rewrite s5_length_done by (autorewrite with s5i_mode s5i_total; exact Hfl).
  rewrite rt_length_done by (rt_cbn; exact Hrfl).
  unfold RI.inf_DONE. cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  apply check_post_n; assumption.
Qed.

(** [arm_CHECK_ok] plus the hypothesis that the written output is bytes (         H1): by the wrap, and at
    auto-detect (wrap 7) by the flags the header left (0 for zlib). *)
Lemma arm_CHECK_ok_x : forall w q,
  inv w q -> RI.q_mode q = RI.M_CHECK ->
  (forall i, 0 <= i < IS.ir_put (IS.w_r w) -> 0 <= RI.o_buf (RI.q_ob q) i < 256) ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK w) (RI.inf_CHECK q).
Proof.
  intros w q Hi Hm Hob. pose proof Hi as [Hc _].
  destruct (icore_hd _ _ Hc) as (_ & _ & _ & _ & Hswr & _).
  destruct Hswr as [Hswr0 | [Hswr5 | [Hswr6 | Hswr7]]].
  - exact (arm_CHECK_raw_ok w q Hi Hm Hswr0).
  - exact (arm_CHECK_zl_ok_x w q Hi Hm (or_introl Hswr5) Hob).
  - exact (arm_CHECK_gz_ok_x w q Hi Hm (or_introl Hswr6) Hob).
  - destruct (Z.eq_dec (IS.is_flags (IS.w_s w)) 0) as [F0|F0].
    + exact (arm_CHECK_zl_ok_x w q Hi Hm (or_intror (conj Hswr7 F0)) Hob).
    + exact (arm_CHECK_gz_ok_x w q Hi Hm (or_intror (conj Hswr7 F0)) Hob).
Qed.

(** [icore] now carries the bytes fact (RT's output buffer holds bytes at every index). *)
Lemma arm_CHECK_ok : forall w q,
  inv w q -> RI.q_mode q = RI.M_CHECK ->
  step_ok (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.arm_CHECK w) (RI.inf_CHECK q).
Proof.
  intros w q Hi Hm. apply arm_CHECK_ok_x; [exact Hi | exact Hm |].
  intros i _. pose proof (proj1 Hi) as Hc. unfold icore in Hc. cbv zeta in Hc.
  repeat match type of Hc with _ /\ (_ /\ _) => apply proj2 in Hc end. exact (proj2 Hc i).
Qed.

End RtBudS.
