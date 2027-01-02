(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DTinRTG — dm0 at every geometry: the RT-only facts of DTinRT / DOutCall / DCallRT at (w, m)
      (              ,           , r0;           s3).

    The 15 / 8 forms in M0J.DTinRT (pbs_g, gw_of_mt, rkI_GW_of, rtin_dcall), M0J.DOutCall (la_nonneg, pbs_of_bi,
    pend_cap) and M0J.DCallRT (rt_bi_g_next_call) restated over the bridge G forms at any geom_ok w m.  The only
    number that moves: the pending buffer is 4 * 2^(m + 6) bytes, 512 .. 131072, so pend_cap is 2^17, not 2^16.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0 Core.Bridge.IRelCallF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dRank Core.ZL2.D4dCall
  Core.ZL2.D4dStored Core.ZL2.D4dTot Core.ZL2.D4dTot3 Core.ZL2.D4dLoop Core.ZL2.D4d14 Core.ZL2.RtDeflate14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** 1. The pending buffer at (w, m) *)

Lemma pbs_gg : forall a b w m c, 1 <= m <= 9 ->
  Chunk.dg_pending_buf_size (cf_geom_g a b w m c) = 2 ^ (m + 6) * 4 /\ 512 <= 2 ^ (m + 6) * 4 <= 131072.
Proof.
  intros a b w m c Hm.
  change (Chunk.dg_pending_buf_size (cf_geom_g a b w m c)) with (Z.shiftl 1 (m + 6) * 4).
  rewrite Z.shiftl_1_l by lia.
  assert (P : 2 ^ 7 <= 2 ^ (m + 6) <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  split; [reflexivity | cbn in P; lia].
Qed.

Lemma gw_of_mt_g : forall w m t, mt_inv_g w m t ->
  RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
  /\ 1 <= Chunk.dg_w_size (RtDeflate14.d_cfg t) /\ Chunk.dg_w_size (RtDeflate14.d_cfg t) <= RtDeflate14.ls_windowsize
    (RtDeflate14.d_ls t)
  /\ 8 <= Chunk.dg_pending_buf_size (RtDeflate14.d_cfg t) /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <=
    RtDeflate14.ls_windowsize (RtDeflate14.d_ls t).
Proof.
  intros w m t M.
  pose proof (mtg_geom _ _ _ M) as (_ & Gm).
  pose proof (mtg_bs _ _ _ M) as B. pose proof (mtg_ms _ _ _ M) as Ms. pose proof (mtg_cfg _ _ _ M) as Cf.
  pose proof (MsDefs.mi_wsize _ Ms) as Ws. pose proof (MsDefs.mi_winsize _ Ms) as Wn.
  pose proof (MsDefs.mi_room _ Ms) as Rm. pose proof (MsDefs.mi_look _ Ms) as Lk.
  split; [exact B|]. split; [lia|]. split; [lia|].
  split; [rewrite Cf; destruct (pbs_gg (RtDeflate14.d_wrap t) (Chunk.dg_level (RtDeflate14.d_cfg t)) w m
    (Chunk.dg_strategy (RtDeflate14.d_cfg t)) Gm)
            as (E & R); rewrite E; lia | lia].
Qed.

Lemma rkI_GW_of_g : forall w m s t pre_out pre_in, dst_rel s t pre_out pre_in -> rt_bi_g w m t -> em_core_bl_w s ->
  D4dRank.rkI t /\ D4dCall.GW t.
Proof.
  intros w m s t pre_out pre_in (_ & _ & Hbw & Hsy & _ & _) Hm Hem.
  destruct Hsy as (Esn & Sn & _). destruct Hbw as (_ & _ & Ebv).
  assert (Biv : 0 <= ubsan_halts.Z.DeflateState.ds_bi_valid s <= 7).
  { destruct Hem as [Hb|H0]; [exact (ecw_biv _ (proj1 (ebw_core _ Hb))) | exact (e0w_biv _ H0)]. }
  assert (Ma_B_G : (0 <= RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) <= 1)
                   /\ RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_strstart (RtDeflate14.d_ls t)
                   /\ 1 <= Chunk.dg_w_size (RtDeflate14.d_cfg t) /\ Chunk.dg_w_size (RtDeflate14.d_cfg t) <=
                     RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)
                   /\ 8 <= Chunk.dg_pending_buf_size (RtDeflate14.d_cfg t)
                   /\ RtDeflate14.ls_strstart (RtDeflate14.d_ls t) <= RtDeflate14.ls_windowsize (RtDeflate14.d_ls t)).
  { destruct Hm as [[[M|(_ & _ & _ & M)] _]|[M0|(_ & _ & _ & M0)]].
    - pose proof (gw_of_mt_g _ _ _ M) as G. split; [destruct (mtg_ma _ _ _ M) as [E|(E & _)]; lia | exact G].
    - pose proof (gw_of_mt_g _ _ _ M) as G. pose proof (mtg_ma _ _ _ M) as Ma.
      assert (Ma' : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0 \/ RtDeflate14.ls_matchavail (RtDeflate14.d_ls t)
        = 1)
        by (destruct Ma as [E|(E & _)]; [left|right]; exact E).
      split; [lia | exact G].
    - pose proof (gw_of_mt_g _ _ _ (m0g_idle _ _ _ M0)) as G. pose proof (m0g_ma _ _ _ M0) as Ma.
      split; [lia | exact G].
    - pose proof (gw_of_mt_g _ _ _ (m0g_idle _ _ _ M0)) as G. pose proof (m0g_ma _ _ _ M0) as Ma.
      assert (Ma' : RtDeflate14.ls_matchavail (RtDeflate14.d_ls t) = 0) by exact Ma.
      split; [lia | exact G]. }
  destruct Ma_B_G as (Ma & B & W1 & W2 & P & S).
  split.
  - unfold D4dRank.rkI. split; [lia|]. split; [exact Ma | exact B].
  - unfold D4dCall.GW, D4dStored.SV. split; [lia|]. split; [exact W1|]. split; [exact W2|]. split; [exact P | exact S].
Qed.

Lemma rtin_dcall_g : forall w m s t pre_out pre_in din room flush rc t1 used made,
  dst_rel s t pre_out pre_in -> rt_bi_g w m t -> em_core_bl_w s -> 0 <= room -> rtin t ->
  (D4d14.rt_dcall14 RtDeflate14.deflate) t din room flush = (rc, t1, used, made) -> rtin t1.
Proof.
  intros w m s t pre_out pre_in din room flush rc t1 used made Hrel Hm Hem Hr H E.
  destruct (rkI_GW_of_g w m s t pre_out pre_in Hrel Hm Hem) as (Hi & Hg).
  unfold D4d14.rt_dcall14 in E.
  change (RtSession.next_call_rt t din room) with (next_call_rt t din room) in E.
  destruct (RtDeflate14.deflate flush (next_call_rt t din room)) as [c t1'|] eqn:Ed.
  - injection E as _ <- _ _.
    exact (rtin_deflate flush (next_call_rt t din room) c t1' Hi Hg Hr Ed (rtin_next_call t din room H)).
  - injection E as _ <- _ _. exact H.
Qed.

(** ** 2. DOutCall facts at (w, m) *)

Lemma la_nonneg_g : forall w m t, rt_bi_g w m t -> 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t).
Proof.
  intros w m t [[[M|(_ & _ & _ & M)] _]|[M0|(_ & _ & L & _)]].
  - exact (MsDefs.mi_look _ (mtg_ms _ _ _ M)).
  - exact (MsDefs.mi_look _ (mtg_ms _ _ _ M)).
  - rewrite (m0g_la _ _ _ M0). lia.
  - rewrite L. lia.
Qed.

Lemma pbs_of_bi_g : forall w m t, rt_bi_g w m t -> Chunk.dg_pending_buf_size (RtDeflate14.d_cfg t) <= 131072.
Proof.
  intros w m t Hm.
  assert (G : forall x, mt_inv_g w m x -> Chunk.dg_pending_buf_size (RtDeflate14.d_cfg x) <= 131072).
  { intros x M. pose proof (mtg_geom _ _ _ M) as (_ & Gm). rewrite (mtg_cfg _ _ _ M).
    destruct (pbs_gg (RtDeflate14.d_wrap x) (Chunk.dg_level (RtDeflate14.d_cfg x)) w m (Chunk.dg_strategy
      (RtDeflate14.d_cfg x)) Gm) as (E & R).
    rewrite E. lia. }
  destruct Hm as [[[M|(_ & _ & _ & M)] _]|[M0|(_ & _ & _ & M0)]].
  - exact (G _ M).
  - exact (G _ M).
  - exact (G _ (m0g_idle _ _ _ M0)).
  - exact (G _ (m0g_idle _ _ _ M0)).
Qed.

(** ** 3. DCallRT: a call boundary keeps rt_bi_g at (w, m) *)

Lemma rt_bi_g_next_call_g : forall w m t inp ao, rt_bi_g w m t ->
  Chunk.zlen inp + 2 ^ 16 < 2 ^ 32 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen inp < 2 ^ 64 -> rt_bi_g w m (next_call_rt t inp ao).
Proof.
  intros w m t inp ao Hm Hlen Hti.
  destruct Hm as [[[H|H] L]|[H|H]].
  - left; split; [left; exact (mt_inv_next_call_g w m _ _ ao H Hlen Hti) | exact L].
  - left; split; [right; exact (fin_inv_next_call_g w m _ _ ao H Hlen Hti) | exact L].
  - right; left; exact (mt0_inv_next_call_g w m _ _ ao H Hlen Hti).
  - right; right; exact (fin0_inv_next_call_g w m _ _ ao H Hlen Hti).
Qed.
