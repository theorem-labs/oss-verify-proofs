(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DDrRT — (c): g-residue's state fact D4dDrain3.DR at a harness call, from J2's r3 relation (              ,
                , NEW;                     ask,                   the lemma that gives DR at ob_call from rbi;
      r1             at EVERY geometry (w, m), for the dm0 -> dm0G REPLACE).

    [dr_at_call]: the RT state at a call boundary, [next_call_rt t din room] with [0 <= room], meets D4dDrain3.DR
    when [t] is related to an S5 state ([dst_rel]), meets RT's between-call invariant [rt_bi_g 15 8], and the S5
    state holds at most 7 bits ([em_core_bl_w]):
    - [rkI]: DTinRT.rkI_GW_of;
    - [LW] and [GS]: the window facts of MsDefs.ms_inv (in mt_inv_g, or in mt0_inv_g's idle view) and the pending
      size 65536 of the (15, 8) geometry;
    - [MLc] off level 0: levels 1-3 hold a short match (ms_fast_inv); levels 4-9 hold the slow bound (ms_slow_inv)
      and are not deflate_fast;
    - level 0: mt0_inv_g's block_start >= 0 and lookahead 0;
    - bits: at most 7 (S5's emitter invariant through bw_rel);
    - room: the call's [room].
    [dr_of_rbi]: the same from DCallRT.rbi.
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
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtSession Core.SwWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dRank Core.ZL2.D4dCall
  Core.ZL2.D4dDrain Core.ZL2.D4dDrain2 Core.ZL2.D4dDrain3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DCallRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTinRTG.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** 1. Pieces *)

(** at most 7 bits held between calls (S5's emitter invariant, through bw_rel; as DOutCall.bv7) *)
Lemma bv7d : forall s t po pi, dst_rel s t po pi -> em_core_bl_w s ->
  0 <= ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) <= 7.
Proof.
  intros s t po pi (_ & _ & (_ & _ & Ebv) & _) Hem. rewrite <- Ebv.
  destruct Hem as [Hb|H0]; [exact (ecw_biv _ (proj1 (ebw_core _ Hb))) | exact (e0w_biv _ H0)].
Qed.

(** the window facts of ms_inv give D4dDrain's [LW] and D4dDrain2's [GS] *)
Lemma lw_gs_of_ms : forall x, MsDefs.ms_inv x -> 8 <= Chunk.dg_pending_buf_size (RtDeflate14.d_cfg x) ->
  D4dDrain.LW x /\ D4dDrain2.GS (RtDeflate14.d_cfg x).
Proof.
  intros x Ms Pb.
  pose proof (MsDefs.mi_wsize _ Ms) as Ws. pose proof (MsDefs.mi_maxdist _ Ms) as Md.
  pose proof (MsDefs.mi_winsize _ Ms) as Wn. pose proof (MsDefs.mi_str _ Ms) as Ss.
  pose proof (MsDefs.mi_look _ Ms) as Lk. pose proof (MsDefs.mi_room _ Ms) as Rm.
  split; [split|].
  - constructor; [lia | lia | rewrite Md; reflexivity].
  - unfold D4dDrain.LWl. repeat split; lia.
  - unfold D4dDrain2.GS. repeat split; lia.
Qed.

Lemma lw_gs_of_mt : forall w m x, mt_inv_g w m x -> D4dDrain.LW x /\ D4dDrain2.GS (RtDeflate14.d_cfg x).
Proof.
  intros w m x M. apply lw_gs_of_ms; [exact (mtg_ms _ _ _ M)|].
  destruct (mtg_geom _ _ _ M) as (_ & Hm).
  rewrite (mtg_cfg _ _ _ M), (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.pbs_gg _
    _ w m _ Hm)).
  pose proof (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.pbs_gg 0 0 w m 0 Hm)).
    lia.
Qed.

(** the match-length bound of the compression function, off level 0 *)
Lemma mlc_of_mt : forall w m x, mt_inv_g w m x -> 1 <= Chunk.dg_level (RtDeflate14.d_cfg x) ->
  D4dDrain2.MLc (RtDeflate14.d_cfg x) (RtDeflate14.ls_matchlen (RtDeflate14.d_ls x)) (RtDeflate14.ls_lookahead
    (RtDeflate14.d_ls x)).
Proof.
  intros w m x M L1. pose proof (mtg_level _ _ _ M) as Lv.
  unfold D4dDrain2.MLc, D4dDrain.MLs, D4dDrain.MLf.
  destruct (Z_le_gt_dec (Chunk.dg_level (RtDeflate14.d_cfg x)) 3) as [L3|L4].
  - destruct (mtg_fast _ _ _ M L3) as (Ml & _).
    split; [right; exact Ml | intros _; right; exact Ml].
  - destruct (mtg_slow _ _ _ M ltac:(lia)) as (Ml & _).
    split; [destruct Ml as [Ml|Ml]; [right; exact Ml | left; exact Ml]|].
    intros F. exfalso. unfold Chunk.cfg_func in F.
    assert (E0 : (Chunk.dg_level (RtDeflate14.d_cfg x) =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (E3 : (Chunk.dg_level (RtDeflate14.d_cfg x) <=? 3) = false) by (apply Z.leb_gt; lia).
    rewrite E0, E3 in F. discriminate F.
Qed.

(** ** 2. DR at a harness call *)

Theorem dr_at_call : forall w m s t po pi din room, dst_rel s t po pi -> rt_bi_g w m t -> em_core_bl_w s ->
  0 <= room -> D4dDrain3.DR (next_call_rt t din room).
Proof.
  intros w m s t po pi din room Hrel Hm Hem Hroom.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rkI_GW_of_g w m s t po pi Hrel Hm
    Hem) as (Ri & _).
  pose proof (bv7d s t po pi Hrel Hem) as Bv.
  assert (LG : D4dDrain.LW t /\ D4dDrain2.GS (RtDeflate14.d_cfg t)).
  { destruct Hm as [[[M|(_ & _ & _ & M)] _]|[M0|(_ & _ & _ & M0)]].
    - exact (lw_gs_of_mt _ _ _ M).
    - exact (lw_gs_of_mt _ _ _ M).
    - exact (lw_gs_of_mt _ _ _ (m0g_idle _ _ _ M0)).
    - exact (lw_gs_of_mt _ _ _ (m0g_idle _ _ _ M0)). }
  assert (MC : Chunk.dg_level (RtDeflate14.d_cfg t) <> 0 ->
               D4dDrain2.MLc (RtDeflate14.d_cfg t) (RtDeflate14.ls_matchlen (RtDeflate14.d_ls t))
                 (RtDeflate14.ls_lookahead (RtDeflate14.d_ls t))).
  { intros N. destruct Hm as [[[M|(_ & _ & _ & M)] L1]|[M0|(_ & _ & _ & M0)]].
    - exact (mlc_of_mt _ _ _ M L1).
    - exact (mlc_of_mt _ _ _ M L1).
    - exfalso. exact (N (m0g_level _ _ _ M0)).
    - exfalso. exact (N (m0g_level _ _ _ M0)). }
  assert (Z0 : Chunk.dg_level (RtDeflate14.d_cfg t) = 0 ->
               0 <= RtDeflate14.ls_blockstart (RtDeflate14.d_ls t) /\ RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) =
                 0).
  { intros E. destruct Hm as [[[M|(_ & _ & _ & M)] L1]|[M0|(_ & _ & _ & M0)]].
    - lia.
    - lia.
    - exact (conj (m0g_bs _ _ _ M0) (m0g_la _ _ _ M0)).
    - exact (conj (m0g_bs _ _ _ M0) (m0g_la _ _ _ M0)). }
  destruct LG as (LW0 & GS0).
  unfold D4dDrain3.DR.
  change (RtDeflate14.d_cfg (next_call_rt t din room)) with (RtDeflate14.d_cfg t).
  change (RtDeflate14.d_ls (next_call_rt t din room)) with (RtDeflate14.d_ls t).
  change (RtDeflate14.d_ts (next_call_rt t din room)) with (RtDeflate14.d_ts t).
  change (RtDeflate14.zs_availout (RtDeflate14.d_strm (next_call_rt t din room))) with room.
  split; [exact Ri|]. split; [exact LW0|]. split; [exact GS0|]. split; [lia|]. split; [lia|].
  split; [exact MC|].
  intros E. destruct (Z0 E) as (B & L). split; [lia|]. split; [exact B | exact L].
Qed.

Corollary dr_of_rbi : forall w m s t po pi din room,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DCallRTG.rbiG w m s t po pi -> 0 <= room ->
  D4dDrain3.DR (next_call_rt t din room).
Proof.
  intros w m s t po pi din room (Hrel & Hm & _ & Hem & _ & _) Hroom.
  exact (dr_at_call w m s t po pi din room Hrel Hm Hem Hroom).
Qed.
