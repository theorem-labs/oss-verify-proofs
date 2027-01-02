(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                         (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* P4 merged UB world (pc-inflate           ,                     ): live references to the other side's twins re-pointed. *)
(*                           (round B of the 1.4 top, TrArms road (A),           s1): rt14 REPLACE; this bridge file
   is stated against RT's 1.4 flavour (Spec.PngModel.Inflate14 via BridgeM.IRelInfl14), carried from            's
   Bridge/Infl 1.4 text by the BridgeM / BridgeW module-path map (                         ) or a 3-way merge
   (                        ) where the twin had diverged. *)
(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; arm_HEAD_zl_ok walks the 1.4
   HEAD order (check, then store wbits if 0) at both wbits cases.  Edits marked [14]. *)
(* BridgeW twin of                         (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IArmHead — pairs I5 (HEAD) and I6 (DICTID/DICT) of          

    HEAD reads the two zlib header bytes.  The gzip branch (wrap 6) is IArmGz's [arm_HEAD_gz_ok] (       , R2 B1);
    at wrap 5 it is closed ([wrap & 2 = 0]); the header checks and the window-size check go to BAD; otherwise the
    trip ends in TYPE, or in DICTID when FDICT is set.  DICTID falls through to DICT, which
    returns [Z_NEED_DICT] ([havedict = 0]): never part of a successful call, so its
    [step_ok] is the trivial case. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeM.IRelArr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IFuelInfl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeM.IRelInfl14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.BridgeM.S5IFields Core.BridgeM.BrAdler.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IInv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmHeadKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.BridgeW.Infl.IArmGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZlibSpec.zmodel.InflateArmsU.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.
(* I3a stage 3 (pc-inflate           ): a guard, so that a slow tactic names its line (600, the fleet's raised value) *)

(* ------------------------------------------------------------------------- *)
(* DICTID (falls through to DICT, which returns Z_NEED_DICT)                 *)
(* ------------------------------------------------------------------------- *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma arm_DICTID_ok : forall c w q,
  ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_DICTID ->
  step_ok (InflateArmsU.arm_DICTID ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref FL w)
    (UB.Spec.PngModel.Inflate.inf_DICTID c q).
Proof.
  intros c w q _ [Hc _] _.
  destruct (icore_hd _ _ Hc) as (Hret & _ & Hhd & _).
  unfold UB.Spec.PngModel.Inflate.inf_DICTID.
  destruct (UB.Spec.PngModel.Inflate.inf_nb 32 (UB.Spec.PngModel.Inflate.q_br q)) as [b|b].
  - unfold UB.Spec.PngModel.Inflate.inf_DICT.
    cbn [UB.Spec.PngModel.Inflate.qmode UB.Spec.PngModel.Inflate.qset_br UB.Spec.PngModel.Inflate.qcheck
      UB.Spec.PngModel.Inflate.qset_z UB.Spec.PngModel.Inflate.qset_st UB.Spec.PngModel.Inflate.set_mode
      UB.Spec.PngModel.Inflate.set_check UB.Spec.PngModel.Inflate.q_st UB.Spec.PngModel.Inflate.s_hdr
         UB.Spec.PngModel.Inflate.h_havedict].
    rewrite Hhd. cbn [step_ok Z.eqb]. discriminate.
  - cbn [step_ok UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.qset_br]. rewrite Hret. intros H. exfalso.
    exact (ok_ne_end H).
Qed.

(* ------------------------------------------------------------------------- *)
(* HEAD                                                                      *)
(* ------------------------------------------------------------------------- *)

(** FCHECK: S5's [shl32]/[wrap64] are identities on the header's ranges. *)
Lemma head_fcheck_eq : forall hold, 0 <= hold < 2 ^ 39 ->
  wrap64 (shl32 (Z.land hold (Z.shiftl 1 8 - 1)) 8 + Z.shiftr hold 8)
  = Z.shiftl (Z.land hold (Z.shiftl 1 8 - 1)) 8 + Z.shiftr hold 8.
Proof.
  intros hold Hh.
  pose proof (land_mask_range hold 8 ltac:(lia)) as Hl.
  pose proof (shiftr_bound hold 39 8 ltac:(lia) Hh) as Hs.
  change (2 ^ 8) with 256 in Hl. change (2 ^ (39 - 8)) with 2147483648 in Hs.
  unfold shl32. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 8) with 256.
  rewrite ?wrap32_id by lia. apply wrap64_id. lia.
Qed.

Lemma head_fcheck_br : forall b, 0 <= ZBitsIn.br_hold b < 2 ^ 39 ->
  wrap64 (shl32 (ZBitsIn.br_bits_of 8 b) 8 + Z.shiftr (ZBitsIn.br_hold b) 8)
  = Z.shiftl (ZBitsIn.br_bits_of 8 b) 8 + Z.shiftr (ZBitsIn.br_hold b) 8.
Proof. intros b H. unfold ZBitsIn.br_bits_of. apply head_fcheck_eq. exact H. Qed.

(** dmax: [shl32 1 len] is [Z.shiftl 1 len] for [len <= 15]. *)
Lemma head_dmax_eq : forall len, 0 <= len <= 15 -> shl32 1 len = Z.shiftl 1 len.
Proof.
  intros len Hl. unfold shl32. rewrite Z.shiftl_1_l. try apply wrap32_id.
  assert (0 < 2 ^ len) by (apply Z.pow_pos_nonneg; lia).
  assert (2 ^ len <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  change (2 ^ 15) with 32768 in *. lia.
Qed.

(** The state HEAD leaves on success: dmax, flags, check, adler and mode written, the reader
    re-initialised past the two header bytes. *)
Lemma head_post : forall w q b1 d mS mR,
  icore w q -> (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 5 \/
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7) -> brel (wbr
    w b1) b1 ->
  ZBitsIn.br_in b1 = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) ->
  ZBitsIn.br_next b1 + ZBitsIn.br_have b1 = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) ->
  mS = UB.Spec.PngModel.Inflate.m_val mR ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_check (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_flags
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_dmax (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) d) 0)
                                             ubsan_halts.ZlibSpec.zmodel.InflateState.iadler32_init) mS)
                (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_adler (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)
                  ubsan_halts.ZlibSpec.zmodel.InflateState.iadler32_init)
                (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold (setbr
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) b1) 0) 0))
        (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qcheck
          (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_flags (UB.Spec.PngModel.Inflate.set_dmax
          (UB.Spec.PngModel.Inflate.q_st q) d) 0))
                                         ubsan_halts.ZlibSpec.zmodel.InflateState.iadler32_init) mR)
                    (ZBitsIn.br_initbits b1)).
Proof.
  intros w q b1 d mS mR Hc Hw5 Hb2 Hin2 Hsum2 HmS.
  destruct (brel_rng _ _ Hb2) as (Hbr2 & Hhr2 & Hn2 & Hv2 & Hnv2).
  unfold icore, iw_rel, ist_core_rel, hdr_rel, win_rel, cur_rel, tab_rel, bld_rel, zstrm_rel in Hc |- *.
  cbv zeta in Hc |- *. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.w_s ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_r].
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  autorewrite with s5i_mode s5i_check s5i_flags s5i_dmax s5ic_adler s5ir_bits s5ir_hold.
  setbr_cbn; rt_cbn. rewrite ?Hin2. conjs.
  (* I3a stage 3: the frame clauses first, and lia last on a context without the wrap's clauses *)
  all: try solve [ assumption | reflexivity | (intros _; split; reflexivity)
                 | (intros _ _; split; reflexivity)
                 | (intros [?Hw6 | [?Hw7 ?Hf]]; exfalso; [destruct Hw5 as [?|?]; congruence | apply Hf; reflexivity])
                 | (clear_wrapcl; lia)
                 | (rewrite Z.pow_0_r; clear_wrapcl; lia) ].
Qed.

(** I3a: [head_post] where the trip also writes the header's window into wbits (it was 0). *)
Lemma head_post_wb : forall w q b1 d mS mR k,
  icore w q -> wb_rng k -> (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 5 \/ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7) -> brel (wbr w b1) b1 ->
  ZBitsIn.br_in b1 = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q) ->
  ZBitsIn.br_next b1 + ZBitsIn.br_have b1 = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + ZBitsIn.br_have
    (UB.Spec.PngModel.Inflate.q_br q) ->
  mS = UB.Spec.PngModel.Inflate.m_val mR ->
  icore (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_mode
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_check (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_flags
    (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_dmax (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_wbits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) k) d) 0)
                                             ubsan_halts.ZlibSpec.zmodel.InflateState.iadler32_init) mS)
                (ubsan_halts.ZlibSpec.zmodel.InflateState.icset_adler (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)
                  ubsan_halts.ZlibSpec.zmodel.InflateState.iadler32_init)
                (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_bits
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.irset_hold (setbr
                  (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) b1) 0) 0))
        (UB.Spec.PngModel.Inflate.qset_br (UB.Spec.PngModel.Inflate.qmode (UB.Spec.PngModel.Inflate.qcheck
          (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_flags (UB.Spec.PngModel.Inflate.set_dmax
          (UB.Spec.PngModel.Inflate.set_wbits (UB.Spec.PngModel.Inflate.q_st q) k) d) 0))
                                         ubsan_halts.ZlibSpec.zmodel.InflateState.iadler32_init) mR)
                    (ZBitsIn.br_initbits b1)).
Proof.
  intros w q b1 d mS mR k Hc Hk Hw5 Hb2 Hin2 Hsum2 HmS.
  exact (head_post (ubsan_halts.ZlibSpec.zmodel.InflateState.mkW (ubsan_halts.ZlibSpec.zmodel.InflateState.iset_wbits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) k) (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))
           (UB.Spec.PngModel.Inflate.qset_st q (UB.Spec.PngModel.Inflate.set_wbits (UB.Spec.PngModel.Inflate.q_st q) k))
             b1 d mS mR (icore_setwb w q k Hc Hk) Hw5 Hb2 Hin2 Hsum2 HmS).
Qed.

(** HEAD on a zlib stream: wrap 5, or (I3a stage 3, pc-inflate           ) auto-detect's wrap 7 on a stream that does
    not open with the gzip magic.  The gzip header (wrap 6, or 7 with the magic) is IArmGz's. *)
Lemma arm_HEAD_zl_ok : forall c w q,
  ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_HEAD ->
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 5
   \/ (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7
       /\ ~ (arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
         w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w)) = 31
             /\ arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c
               w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
               1) = 139))) ->
  step_ok (InflateArmsU.arm_HEAD ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w)
    (UB.Spec.PngModel.Inflate14.inf_HEAD14 c q).   (* [14] RT14 *)
Proof.
  intros c w q Hctx Hi Hm Hzl. pose proof Hi as [Hc _].
  pose proof (icore_brel _ _ Hc) as Hb.
  destruct (icore_hd _ _ Hc) as (Hret & Hwr & _ & Hwb & _ & Hswb).
  assert (Hw57 : ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 5
    \/ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) = 7)
    by (destruct Hzl as [E | (E & _)]; [left | right]; exact E).
  assert (HW0 : (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =? 0)
    = false) by (destruct Hw57 as [E|E]; rewrite E; reflexivity).
  assert (HW1 : (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s
    w)) 1 =? 0) = false) by (destruct Hw57 as [E|E]; rewrite E; reflexivity).
  unfold UB.Spec.PngModel.Inflate14.inf_HEAD14. cbv zeta. rewrite Hwr, HW0. cbv beta iota.   (* [14] RT14 *)
  (* NEEDBITS(16); its input-exhaustion leave keeps [q_ret = Z_OK] *)
  destruct (UB.Spec.PngModel.Inflate.inf_nb 16 (UB.Spec.PngModel.Inflate.q_br q)) as [b|b] eqn:Hnb;
    [| cbn [step_ok UB.Spec.PngModel.Inflate.q_ret UB.Spec.PngModel.Inflate.qset_br]; rewrite Hret; intros H; exfalso;
      exact (ok_ne_end H)].
  destruct (needbits_sim w (UB.Spec.PngModel.Inflate.q_br q) b 16 Hb ltac:(lia) Hnb) as (E1 & Hb1 & H16 & Hin1 & Hsum1).
  destruct (brel_rng _ _ Hb1) as (Hbr1 & Hhr1 & Hn1 & Hv1 & Hnv1).
  (* the gzip test fails: wrap 5 has no gzip bit; at wrap 7 the two bytes read are not the magic *)
  assert (HWg : negb (Z.land (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wrap
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w)) 2 =? 0) && (ZBitsIn.br_hold b =? 35615) = false).
  { destruct Hzl as [H5 | (H7 & NM)]; [rewrite H5; reflexivity|].
    rewrite H7. change (negb (Z.land 7 2 =? 0)) with true. cbn [andb]. apply Z.eqb_neq. intros Eh. apply NM.
    pose proof (proj2 Hi) as Hmd. unfold imode in Hmd. cbv zeta in Hmd. rewrite Hm in Hmd.
    destruct (proj2 (proj2 Hmd) H7) as (B0 & _ & _).
    pose proof Hb as (Hh0 & Hbb0 & Hn0 & _ & Hnn0 & _ & _ & _ & Hhr0 & Hin0).
    assert (Hrb0 : ZBitsIn.br_bits (UB.Spec.PngModel.Inflate.q_br q) = 0) by (rewrite <- Hbb0; exact B0).
    assert (Hrh0 : ZBitsIn.br_hold (UB.Spec.PngModel.Inflate.q_br q) = 0) by (rewrite <- Hh0; rewrite B0, Z.pow_0_r in
      Hhr0; lia).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.UB.BridgeW.Infl.IGzKit.nb16_0 _ _ Hrb0 Hnb)
      as (_ & _ & Hho1).
    rewrite Hho1, Hrh0, Z.shiftl_mul_pow2 in Eh by lia. change (2 ^ 8) with 256 in Eh.
    destruct (Hin0 _ Hnn0) as (E0 & R0).
    destruct (Hin0 (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) +
      1) ltac:(lia)) as (E1' & R1).
    rewrite Hn0 in E0, R0, E1', R1. rewrite Hn0, E0, E1'. lia. }
  unfold InflateArmsU.arm_HEAD.
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.gs]. rewrite HW0. cbv
    beta iota.
  rewrite (abind_ARun _ _ _ _ _ E1). cbv beta.
  rewrite (abind_ARun _ _ _ _ _ (hold_sim _ _ Hb1)). cbv beta.
  (* the gzip branch is closed *)
  rewrite HWg. cbn [andb].
  (* FCHECK *)
  rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ 8 Hb1 ltac:(lia))). cbv beta.
  rewrite HW1. cbn [orb]. clear HW0 HW1 HWg Hzl.
  rewrite head_fcheck_br.
  2:{ assert (2 ^ ZBitsIn.br_bits b <= 2 ^ 39) by (apply Z.pow_le_mono_r; lia). lia. }
  destruct ((Z.shiftl (ZBitsIn.br_bits_of 8 b) 8 + Z.shiftr (ZBitsIn.br_hold b) 8) mod 31 =? 0)
    eqn:Hfc; cbn [negb];
    [| cbn [step_ok]; intros H; exfalso; apply H; reflexivity].
  (* method *)
  rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ 4 Hb1 ltac:(lia))). cbv beta.
  change Z_DEFLATED with 8. change Base.Z_DEFLATED with 8.
  destruct (ZBitsIn.br_bits_of 4 b =? 8) eqn:Hdef; cbn [negb];
    [| cbn [step_ok]; intros H; exfalso; apply H; reflexivity].
  (* window size *)
  destruct (dropbits_sim _ _ 4 Hb1 ltac:(lia)) as [E2 Hb2]. rewrite wbr_wbr in E2, Hb2.
  assert (Hin2 : ZBitsIn.br_in (ZBitsIn.br_dropbits 4 b) = ZBitsIn.br_in (UB.Spec.PngModel.Inflate.q_br q)) by exact
    Hin1.
  assert (Hsum2 : ZBitsIn.br_next (ZBitsIn.br_dropbits 4 b) + ZBitsIn.br_have (ZBitsIn.br_dropbits 4 b)
                  = ZBitsIn.br_next (UB.Spec.PngModel.Inflate.q_br q) + ZBitsIn.br_have (UB.Spec.PngModel.Inflate.q_br
                    q)) by exact Hsum1.
  assert (Hbt2 : 4 <= ZBitsIn.br_bits (ZBitsIn.br_dropbits 4 b)) by (cbn [ZBitsIn.br_dropbits ZBitsIn.br_bits]; lia).
  remember (ZBitsIn.br_dropbits 4 b) as b1 eqn:Eb1. clear Eb1.
  rewrite (abind_ARun _ _ _ _ _ E2). cbv beta.
  rewrite (abind_ARun _ _ _ _ _ (bits_sim _ _ 4 Hb2 ltac:(lia))). cbv beta.
  (*         (zmodel port): zmodel's HEAD keeps zlib 1.2.16's window-size check under [iv_16]; ivar_ref has it
     false, so the arm is Z/'s *)
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.iv_16 ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref]. cbv iota.
  (* I3a: wbits 0 (windowBits 0 / 32) takes the header's window; any other must hold it *)
  (* [14] rt14: the 1.4 HEAD reads the state, checks the window size (a nonzero wbits must hold it), and only then
     stores wbits if it is 0 (zlib 1.4 inflate.c l.548-554) *)
  rewrite ?Hwb. cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret
    ubsan_halts.ZlibSpec.zmodel.InflateState.gs]. rewrite ?wbr_s, ?Hwb.
  destruct (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) =? 0)
    eqn:Ewb0; cbn [negb andb]; cbv beta iota.
  { rewrite ?Z.ltb_irrefl, ?orb_false_r.
    destruct (15 <? ZBitsIn.br_bits_of 4 b1 + 8) eqn:Hws;
      [cbn [step_ok]; intros H; exfalso; apply H; reflexivity |].
    cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret
      ubsan_halts.ZlibSpec.zmodel.InflateState.gs ubsan_halts.ZlibSpec.zmodel.InflateState.us]. rewrite ?wbr_s.
    cbn [UB.Spec.PngModel.Inflate.set_wbits UB.Spec.PngModel.Inflate.s_win UB.Spec.PngModel.Inflate.w_wbits].
      autorewrite with s5i_wbits.
    rewrite ?Z.ltb_irrefl, ?orb_false_r, ?Hws.
    assert (Hlen : 0 <= ZBitsIn.br_bits_of 4 b1 + 8 <= 15).
    { apply Z.ltb_ge in Hws.
      pose proof (land_mask_range (ZBitsIn.br_hold b1) 4 ltac:(lia)) as Hl. change (2 ^ 4) with 16 in Hl.
      unfold ZBitsIn.br_bits_of in *. lia. }
    cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret
      ubsan_halts.ZlibSpec.zmodel.InflateState.gs ubsan_halts.ZlibSpec.zmodel.InflateState.gr
      ubsan_halts.ZlibSpec.zmodel.InflateState.us ubsan_halts.ZlibSpec.zmodel.InflateState.uc
      ubsan_halts.ZlibSpec.zmodel.InflateState.ur ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
      ubsan_halts.ZlibSpec.zmodel.InflateArms.set_adler_check InflateArmsU.aux
      ubsan_halts.ZlibSpec.zmodel.InflateState.iv_aux
         ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ubsan_halts.ZlibSpec.zmodel.InflateArms.HOLD].
    unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.INITBITS, ubsan_halts.ZlibSpec.zmodel.InflateState.ur.
    autorewrite with s5w. rewrite ?wbr_s, ?wbr_c, ?wbr_r.
    cbn [UB.Spec.PngModel.Inflate.set_wbits UB.Spec.PngModel.Inflate.s_win UB.Spec.PngModel.Inflate.w_wbits]. rewrite
      ?Z.ltb_irrefl. cbn [orb].
    cbn [step_ok]. intros _. eexists. split; [reflexivity|].
    rewrite head_dmax_eq by exact Hlen.
    rewrite <- (proj2 BrAdler.br_adler32_init).
    apply inv_eta. autorewrite with s5w. rewrite ?wbr_s, ?wbr_c, ?wbr_r.
    split.
    - apply head_post_wb; try assumption; try exact Hlen;
        try (setbr_cbn; destruct (Z.land (ZBitsIn.br_hold b1) 512 =? 0); reflexivity).
    - unfold imode. rt_cbn. destruct (Z.land (ZBitsIn.br_hold b1) 512 =? 0); exact I. }
  rewrite ?Hwb.   (* [14] *)
  destruct ((15 <? ZBitsIn.br_bits_of 4 b1 + 8) || (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_s w) <? ZBitsIn.br_bits_of 4 b1 + 8)) eqn:Hws;
    [cbn [step_ok]; intros H; exfalso; apply H; reflexivity |].
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret].
  assert (Hlen : 0 <= ZBitsIn.br_bits_of 4 b1 + 8 <= 15).
  { apply orb_false_iff in Hws. destruct Hws as [Hws _]. apply Z.ltb_ge in Hws.
    pose proof (land_mask_range (ZBitsIn.br_hold b1) 4 ltac:(lia)) as Hl. change (2 ^ 4) with 16 in Hl.
    unfold ZBitsIn.br_bits_of in *. lia. }
  (* success: dmax, flags, check, mode, INITBITS *)
  cbn [ubsan_halts.ZlibSpec.zmodel.InflateState.abind ubsan_halts.ZlibSpec.zmodel.InflateState.aret
    ubsan_halts.ZlibSpec.zmodel.InflateState.gs ubsan_halts.ZlibSpec.zmodel.InflateState.gr
    ubsan_halts.ZlibSpec.zmodel.InflateState.us ubsan_halts.ZlibSpec.zmodel.InflateState.uc
    ubsan_halts.ZlibSpec.zmodel.InflateState.ur ubsan_halts.ZlibSpec.zmodel.InflateArms.set_mode
    ubsan_halts.ZlibSpec.zmodel.InflateArms.set_adler_check InflateArmsU.aux
    ubsan_halts.ZlibSpec.zmodel.InflateState.iv_aux
       ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref ubsan_halts.ZlibSpec.zmodel.InflateArms.HOLD].
  unfold ubsan_halts.ZlibSpec.zmodel.InflateArms.INITBITS, ubsan_halts.ZlibSpec.zmodel.InflateState.ur.
  autorewrite with s5w. rewrite ?wbr_s, ?wbr_c, ?wbr_r.
  cbn [step_ok]. intros _. eexists. split; [reflexivity|].
  rewrite head_dmax_eq by exact Hlen.
  rewrite <- (proj2 BrAdler.br_adler32_init).
  apply inv_eta. autorewrite with s5w. rewrite ?wbr_s, ?wbr_c, ?wbr_r.
  split.
  - apply head_post; try assumption. setbr_cbn. destruct (Z.land (ZBitsIn.br_hold b1) 512 =? 0); reflexivity.
  - unfold imode. rt_cbn. destruct (Z.land (ZBitsIn.br_hold b1) 512 =? 0); exact I.
Qed.

(** HEAD, by the wrap: raw never meets it (imode); zlib, gzip, and auto-detect by the stream's first two bytes. *)
Lemma arm_HEAD_ok : forall c w q,
  ctx_rel FL c -> inv w q -> UB.Spec.PngModel.Inflate.q_mode q = UB.Spec.PngModel.Inflate.M_HEAD ->
  step_ok (InflateArmsU.arm_HEAD ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref w)
    (UB.Spec.PngModel.Inflate14.inf_HEAD14 c q).   (* [14] *)
Proof.
  intros c w q Hctx Hi Hm. pose proof Hi as [Hc _].
  destruct (icore_hd _ _ Hc) as (_ & _ & _ & _ & Hswr & _).
  destruct Hswr as [Hswr0 | [Hswr5 | [Hswr6 | Hswr7]]].
  - exfalso. pose proof (proj2 Hi) as Hmd0. unfold imode in Hmd0. cbv zeta in Hmd0. rewrite Hm in Hmd0.
    exact (proj1 Hmd0 Hswr0).
  - exact (arm_HEAD_zl_ok c w q Hctx Hi Hm (or_introl Hswr5)).
  - exact (arm_HEAD_gz_ok c w q Hctx Hi Hm (or_introl Hswr6)).
  - destruct (Z.eq_dec (arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
    (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w))) 31) as [M0|M0];
      [destruct (Z.eq_dec (arr_get (ubsan_halts.ZlibSpec.zmodel.InflateState.ic_input
        (ubsan_halts.ZlibSpec.zmodel.InflateState.w_c w)) (ubsan_halts.ZlibSpec.zmodel.InflateState.ir_next
        (ubsan_halts.ZlibSpec.zmodel.InflateState.w_r w) + 1)) 139) as [M1|M1] |].
    + exact (arm_HEAD_gz_ok c w q Hctx Hi Hm (or_intror (conj Hswr7 (conj M0 M1)))).
    + exact (arm_HEAD_zl_ok c w q Hctx Hi Hm (or_intror (conj Hswr7 (fun H => M1 (proj2 H))))).
    + exact (arm_HEAD_zl_ok c w q Hctx Hi Hm (or_intror (conj Hswr7 (fun H => M0 (proj1 H))))).
Qed.

End RtBudS.
