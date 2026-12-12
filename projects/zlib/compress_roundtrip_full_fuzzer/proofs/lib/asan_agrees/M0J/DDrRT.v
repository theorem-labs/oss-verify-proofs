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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallR2 asan_agrees.Bridge.IRelCallL0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.Risk Require MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtSession plain_halts.SwWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZL2.D4dRank asan_agrees.ZL2.D4dCall plain_halts.ZL2.D4dDrain asan_agrees.ZL2.D4dDrain2 asan_agrees.ZL2.D4dDrain3.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRTG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(** ** 1. Pieces *)

(** at most 7 bits held between calls (S5's emitter invariant, through bw_rel; as DOutCall.bv7) *)
Lemma bv7d : forall s t po pi, dst_rel s t po pi -> em_core_bl_w s ->
  0 <= ZBitsOut.bw_valid (RT.ts_bw (RD.d_ts t)) <= 7.
Proof.
  intros s t po pi (_ & _ & (_ & _ & Ebv) & _) Hem. rewrite <- Ebv.
  destruct Hem as [Hb|H0]; [exact (ecw_biv _ (proj1 (ebw_core _ Hb))) | exact (e0w_biv _ H0)].
Qed.

(** the window facts of ms_inv give D4dDrain's [LW] and D4dDrain2's [GS] *)
Lemma lw_gs_of_ms : forall x, MsDefs.ms_inv x -> 8 <= RC.dg_pending_buf_size (RD.d_cfg x) ->
  D4dDrain.LW x /\ D4dDrain2.GS (RD.d_cfg x).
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

Lemma lw_gs_of_mt : forall w m x, mt_inv_g w m x -> D4dDrain.LW x /\ D4dDrain2.GS (RD.d_cfg x).
Proof.
  intros w m x M. apply lw_gs_of_ms; [exact (mtg_ms _ _ _ M)|].
  destruct (mtg_geom _ _ _ M) as (_ & Hm).
  rewrite (mtg_cfg _ _ _ M), (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.pbs_gg _ _ w m _ Hm)).
  pose proof (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.pbs_gg 0 0 w m 0 Hm)). lia.
Qed.

(** the match-length bound of the compression function, off level 0 *)
Lemma mlc_of_mt : forall w m x, mt_inv_g w m x -> 1 <= RC.dg_level (RD.d_cfg x) ->
  D4dDrain2.MLc (RD.d_cfg x) (RD.ls_matchlen (RD.d_ls x)) (RD.ls_lookahead (RD.d_ls x)).
Proof.
  intros w m x M L1. pose proof (mtg_level _ _ _ M) as Lv.
  unfold D4dDrain2.MLc, D4dDrain.MLs, D4dDrain.MLf.
  destruct (Z_le_gt_dec (RC.dg_level (RD.d_cfg x)) 3) as [L3|L4].
  - destruct (mtg_fast _ _ _ M L3) as (Ml & _).
    split; [right; exact Ml | intros _; right; exact Ml].
  - destruct (mtg_slow _ _ _ M ltac:(lia)) as (Ml & _).
    split; [destruct Ml as [Ml|Ml]; [right; exact Ml | left; exact Ml]|].
    intros F. exfalso. unfold RC.cfg_func in F.
    assert (E0 : (RC.dg_level (RD.d_cfg x) =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (E3 : (RC.dg_level (RD.d_cfg x) <=? 3) = false) by (apply Z.leb_gt; lia).
    rewrite E0, E3 in F. discriminate F.
Qed.

(** ** 2. DR at a harness call *)

Theorem dr_at_call : forall w m s t po pi din room, dst_rel s t po pi -> rt_bi_g w m t -> em_core_bl_w s ->
  0 <= room -> D4dDrain3.DR (next_call_rt t din room).
Proof.
  intros w m s t po pi din room Hrel Hm Hem Hroom.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.rkI_GW_of_g w m s t po pi Hrel Hm Hem) as (Ri & _).
  pose proof (bv7d s t po pi Hrel Hem) as Bv.
  assert (LG : D4dDrain.LW t /\ D4dDrain2.GS (RD.d_cfg t)).
  { destruct Hm as [[[M|(_ & _ & _ & M)] _]|[M0|(_ & _ & _ & M0)]].
    - exact (lw_gs_of_mt _ _ _ M).
    - exact (lw_gs_of_mt _ _ _ M).
    - exact (lw_gs_of_mt _ _ _ (m0g_idle _ _ _ M0)).
    - exact (lw_gs_of_mt _ _ _ (m0g_idle _ _ _ M0)). }
  assert (MC : RC.dg_level (RD.d_cfg t) <> 0 ->
               D4dDrain2.MLc (RD.d_cfg t) (RD.ls_matchlen (RD.d_ls t)) (RD.ls_lookahead (RD.d_ls t))).
  { intros N. destruct Hm as [[[M|(_ & _ & _ & M)] L1]|[M0|(_ & _ & _ & M0)]].
    - exact (mlc_of_mt _ _ _ M L1).
    - exact (mlc_of_mt _ _ _ M L1).
    - exfalso. exact (N (m0g_level _ _ _ M0)).
    - exfalso. exact (N (m0g_level _ _ _ M0)). }
  assert (Z0 : RC.dg_level (RD.d_cfg t) = 0 ->
               0 <= RD.ls_blockstart (RD.d_ls t) /\ RD.ls_lookahead (RD.d_ls t) = 0).
  { intros E. destruct Hm as [[[M|(_ & _ & _ & M)] L1]|[M0|(_ & _ & _ & M0)]].
    - lia.
    - lia.
    - exact (conj (m0g_bs _ _ _ M0) (m0g_la _ _ _ M0)).
    - exact (conj (m0g_bs _ _ _ M0) (m0g_la _ _ _ M0)). }
  destruct LG as (LW0 & GS0).
  unfold D4dDrain3.DR.
  change (RD.d_cfg (next_call_rt t din room)) with (RD.d_cfg t).
  change (RD.d_ls (next_call_rt t din room)) with (RD.d_ls t).
  change (RD.d_ts (next_call_rt t din room)) with (RD.d_ts t).
  change (RD.zs_availout (RD.d_strm (next_call_rt t din room))) with room.
  split; [exact Ri|]. split; [exact LW0|]. split; [exact GS0|]. split; [lia|]. split; [lia|].
  split; [exact MC|].
  intros E. destruct (Z0 E) as (B & L). split; [lia|]. split; [exact B | exact L].
Qed.

Corollary dr_of_rbi : forall w m s t po pi din room,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRTG.rbiG w m s t po pi -> 0 <= room ->
  D4dDrain3.DR (next_call_rt t din room).
Proof.
  intros w m s t po pi din room (Hrel & Hm & _ & Hem & _ & _) Hroom.
  exact (dr_at_call w m s t po pi din room Hrel Hm Hem Hroom).
Qed.
