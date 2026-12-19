(** * J2M3.M3BndK — the boundary form [m3_bnd] is kept by deflateParams' [params_set] (            , 2026-11-03)

    M3 crosses configuration classes at a block boundary: the old class's open state gives [m3_bnd] (its owner's
    [m3_bnd_of_*]), [params_set] keeps [m3_bnd] at ANY level and strategy ([m3_bnd_params], here), and [m3_bnd] at
    the new configuration gives the new class's open state (the converse directions, M3's).
    - the stream, the item chain and tile, the boundary and room: [params_set] moves none of them
      ([params_set_keeps]); the events' decode facts and the geometry read the configuration through [dg_frame];
    - the window and hash: M3Gen's [park_params_v] (DsInv at the new [park_view]), [pend_ok_params];
    - the trees: only [ts_matches] can change ([dfsnap_params]);
    - [m3_rt]: the shared params lemmas.  Leaving deflate_slow needs [matchlen < 3]: [f2_lt3] at lookahead 0.
      [bs_inv] needs [strstart = block_start] and [matchavail = 0]: the boundary and [bd_of_inv].

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SwWin SwTally SwChain SwInv SwEv SwStep SwPend RtSession
  ZRTreeState DfArm J2M1.M1Session.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Ledger M2Pend M2Small M2Inv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Sf0Pk M3Bnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsPl RtParamsLf RtParamsBs RtParamsBsD
  RtParamsIns RtParamsInsD RtParamsMl.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** [params_set] changes the trees only in [ts_matches], which [DfSnap] does not read. *)
Lemma dfsnap_params : forall lv sg t, DfSnap (d_ts t) -> DfSnap (d_ts (params_set lv sg t)).
Proof.
  intros lv sg t H. unfold params_set. cbv zeta.
  destruct (negb (Z.eqb (dg_level (d_cfg t)) lv)).
  - destruct ((Z.eqb (dg_level (d_cfg t)) 0) && negb (Z.eqb (ts_matches (d_ts t)) 0)).
    + destruct t as [c st lf w ts l sm]. destruct ts. exact H.
    + destruct t as [c st lf w ts l sm]. exact H.
  - destruct t as [c st lf w ts l sm]. exact H.
Qed.

Theorem m3_bnd_params : forall wbits t fed lv sg, m3_bnd wbits t fed -> m3_bnd wbits (params_set lv sg t) fed.
Proof.
  intros wbits t fed lv sg
    (hdr & its & slid & Ins & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15
     & B16 & B17 & B18).
  destruct B18 as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct (params_set_keeps lv sg t) as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
  pose proof (params_set_frame lv sg t) as F.
  destruct (park_params_v (m1_wrap wbits) slid Ins [] t lv sg B8 Rm0) as [D' _].
  exists hdr, its, slid, Ins.
  split; [exact B1|].
  split; [rewrite K3; exact B2|].
  split; [rewrite K4; exact B3|].
  split; [rewrite K1; exact (m1_evs_ok_frame _ _ _ _ _ F B4)|].
  split; [exact B5|].
  split; [rewrite K2, K1; exact B6|].
  split; [rewrite K1, K8; exact B7|].
  split; [exact D'|].
  split; [exact (pend_ok_params Ins t lv sg B9)|].
  split; [rewrite K1; exact B10|].
  split; [rewrite K9; exact B11|].
  split; [rewrite K7, K8; exact B12|].
  split; [rewrite K1; exact B13|].
  split; [exact (geomok2_frame _ _ _ _ F B14)|].
  split; [rewrite (dg_frame_symend _ _ F); exact B15|].
  split; [exact (dfsnap_params lv sg t B16)|].
  split; [rewrite K1; exact B17|].
  (* m3_rt *)
  refine (conj (params_m0 lv sg t Rm0) (conj _ (conj (params_ml lv sg t Rml) (conj _ (conj _ (params_ins lv sg t Rins)))))).
  - apply params_pl; [exact Rpl|]. intros _ _. exact (proj2 (f2_lt3 t Rpl Rml B11)).
  - intros Hb. rewrite K5. rewrite K3 in Hb. exact (Rlf Hb).
  - apply params_bs_r4; [exact Rbs|]. left. split; [exact B12|]. exact (proj1 (bd_of_inv t Rbs B12)).
Qed.

(* ========================================================================== *)
(** ** The converse at an SF0 configuration                                     *)
(* ========================================================================== *)

Lemma iv_ts : forall t, d_ts (ins_view t) = d_ts t.
Proof. intros []. reflexivity. Qed.

(** [m3_bnd] at a compressing level with an SF0 strategy is M2's open state (r2: M2 r4's [ins_ok] holds at lookahead 0; r1 took [ins_small] (which [m3_bnd]
    does not carry: after level 0 the parked inserts can be many,                         item 4).  The side
    invariant at the new function: no token, no pending match (the boundary), prevlen and matchlen below 3
    ([f2_lt3]), block_start >= 0 (strstart >= 0 at the boundary). *)
Theorem m2_open_of_m3_bnd : forall wbits t fed,
  m3_bnd wbits t fed -> 1 <= dg_level (d_cfg t) <= 9 -> m1_strat_ok (dg_strategy (d_cfg t)) ->
  m2_open wbits t fed.
Proof.
  intros wbits t fed
    (hdr & its & slid & Ins & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15
     & B16 & B17 & B18) Hlv Hst.
  assert (L0 : dg_level (d_cfg t) <> 0) by lia.
  rewrite (park_view_lz t L0) in B8.
  destruct B18 as (Rm0 & Rpl & Rml & Rlf & Rbs & Rins).
  destruct (f2_lt3 t Rpl Rml B11) as [P3 M3].
  pose proof (proj1 (bd_of_inv t Rbs B12)) as Ma0.
  pose proof (wi_ss _ _ _ _ (di_win _ _ _ _ _ _ B8)) as Ss0.
  destruct (iv_fields t) as (I1 & I2 & I3 & I4 & I5 & I6).
  rewrite I2 in Ss0.
  assert (Sld : SldInv (d_cfg t) (d_ls (ins_view t))).
  { unfold SldInv. rewrite I2, I3. intros Hn. lia. }
  exists hdr, its, slid, Ins, [].
  split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|].
  split; [exact B6|]. split; [exact B7|].
  split; [split; [exact B8 | exact B9]|].
  split; [rewrite B10, app_nil_r; exact B13|].
  split; [exact (conj B14 (conj Hlv (conj Hst B15)))|].
  split.
  - split.
    + intros _. unfold ZRSideInv. rewrite iv_ts. destruct B16 as (T1 & T2 & T3).
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [constructor|]. split; [|exact Sld].
      unfold FarPend. rewrite I6. intros E. unfold MIN_MATCH in *. lia.
    + intros _. split; [exact Sld|]. split; [|rewrite iv_ts; exact B16].
      unfold DfSide. rewrite I4, I5, I6. exact (conj Ma0 (conj P3 M3)).
  - split; [exact B17 | unfold ins_ok, ins_ok_l; right; exact B11].
Qed.
