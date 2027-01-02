(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DOutCall — (c): OB_CALL assembled (              ,           , NEW;           split:               
      assembles OB_CALL from the bridge's pending capacity and the RT deflate path lemmas, which              proves).

    [ob_call : OB_PATH_B1 -> OB_PATH_B2 -> OB_PATH_FCL -> OB_CALL].  The call is M0's: dcall_rbi on the zero-junk
    state gives the RT call's result and J2's r3 relation after it, so the RT state after the call has the bridge's
    facts (rkI / GW, lookahead and bit count in range, pending at most pending_buf_size <= 131072 bytes).
    r4 (          , the dm0 -> dm0G REPLACE): at EVERY geometry (w, m) of dm0, with DOutStmt r1's W = 2^24.
    - next call: |unread| grows by |extra|, the budget by 7 W |extra|, the work by 6 W |extra|, a credit by at most
      336 (paid by W |extra| when extra is not empty; unchanged otherwise);
    - a call that lowers the work or the phase (D4dCall2.call_rank) pays W: it writes at most room (65536) bytes and
      leaves at most 8 * 131072 + 16 pending bits;
    - a call that keeps both writes at most one marker (CallOK); OB_PATH_B1 / OB_PATH_B2 say the credit paid for it
      and any credit after it is paid by 6 bytes written or a full room (room at least 7 at flushes 1-3);
    - a call at FINISH_STATE with another flush is deflate()'s Z_STREAM_ERROR (no change).
    r3 (      ): DOutPaths r1's OB_PATH_B2 / OB_PATH_FCL take D4dDrain3.DR at the call state; it comes from
    M0J.DDrRT.dr_of_rbi.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0 Core.Bridge.IRelCallM5R
  Core.Bridge.IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.Risk.MsDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dLoop Core.ZL2.D4d14
  Core.ZL2.RtDeflate14 Core.ZL2.D4dRank Core.ZL2.D4dCall Core.ZL2.D4dCall2 Core.ZL2.D4dRoom Core.ZL2.D4dRoom3
  Core.ZL2.D4d14Calls.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DM0Pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTinRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DOutStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DOutPaths.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DOutPaths14.   (* [fb14]
  DOutPaths' RT paths at the twin's call *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DDrRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkit_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkit_tac.slia_W5R_P_Z_dkit. (* slia pin (
  applier): winner W5R/P/Z_dkit.v *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


(** ** 1. Bridge facts at a related state *)

Lemma slice_bytes : forall (a : arr) k ofs, (forall i, 0 <= i < arr_len a -> 0 <= arr_get a i < 256) ->
  0 <= ofs -> ofs + Z.of_nat k <= arr_len a -> Forall (fun b => 0 <= b < 256) (arr_slice_nat a ofs k).
Proof.
  intros a k. induction k as [|k IH]; intros ofs H O L; cbn [arr_slice_nat]; [constructor|].
  constructor; [apply H; lia | apply IH; [exact H | lia | lia]].
Qed.

Lemma zs_in_bytes : forall s t po pi, dst_rel s t po pi -> Forall (fun b => 0 <= b < 256) (RtDeflate14.zs_in
  (RtDeflate14.d_strm t)).
Proof.
  intros s t po pi (_ & _ & _ & _ & _ & (N0 & A0 & NA & B0 & Sl0 & _)).
  rewrite <- Sl0. unfold arr_slice. apply slice_bytes; [exact B0 | exact N0 | lia].
Qed.

Lemma la_nonneg : forall w m t, rt_bi_g w m t -> 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t).
Proof.
  intros w m t [[[M|(_ & _ & _ & M)] _]|[M0|(_ & _ & L & _)]].
  - exact (MsDefs.mi_look _ (mtg_ms _ _ _ M)).
  - exact (MsDefs.mi_look _ (mtg_ms _ _ _ M)).
  - rewrite (m0g_la _ _ _ M0). lia.
  - rewrite L. lia.
Qed.

Lemma pbs_of_bi : forall w m t, rt_bi_g w m t -> Chunk.dg_pending_buf_size (RtDeflate14.d_cfg t) <= 131072.
Proof.
  intros w m t Hm.
  assert (G : forall x, mt_inv_g w m x -> Chunk.dg_pending_buf_size (RtDeflate14.d_cfg x) <= 131072).
  { intros x M. destruct (mtg_geom _ _ _ M) as (_ & Hm8).
    rewrite (mtg_cfg _ _ _ M), (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.pbs_gg
      _ _ w m _ Hm8)).
    pose proof (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.pbs_gg 0 0 w m 0 Hm8)).
      lia. }
  destruct Hm as [[[M|(_ & _ & _ & M)] _]|[M0|(_ & _ & _ & M0)]].
  - exact (G _ M).
  - exact (G _ M).
  - exact (G _ (m0g_idle _ _ _ M0)).
  - exact (G _ (m0g_idle _ _ _ M0)).
Qed.

Lemma pend_cap : forall w m s t po pi, dst_rel s t po pi -> rt_bi_g w m t ->
  Chunk.zlen (ZBitsOut.bw_out (PngModel.Trees.ts_bw (RtDeflate14.d_ts t))) <= 131072.
Proof.
  intros w m s t po pi Hrel Hm. pose proof (pbs_of_bi w m t Hm) as P.
  destruct Hrel as (G & _ & ((P0 & P1 & P2 & Psl) & _) & _).
  destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gp).
  rewrite <- Psl. pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.ds_pending_buf s)
    (ubsan_halts.Z.DeflateState.ds_pending_out s) (ubsan_halts.Z.DeflateState.ds_pending s)) as L.
  unfold zlength in L. unfold Chunk.zlen. rewrite L. lia.
Qed.

(** at most 7 bits held between calls (S5's emitter invariant, through bw_rel) *)
Lemma bv7 : forall s t po pi, dst_rel s t po pi -> em_core_bl_w s ->
  0 <= ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts t)) <= 7.
Proof.
  intros s t po pi (_ & _ & (_ & _ & Ebv) & _) Hem. rewrite <- Ebv.
  destruct Hem as [Hb|H0]; [exact (ecw_biv _ (proj1 (ebw_core _ Hb))) | exact (e0w_biv _ H0)].
Qed.

Lemma rkC_nonneg : forall t, D4dRank.rkI t -> 0 <= RtDeflate14.ls_lookahead (RtDeflate14.d_ls t) -> 0 <= D4dRank.rkC t.
Proof.
  intros t (I1 & I2 & I3) L. unfold D4dRank.rkC.
  assert (Z0 : 0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia). lia.
Qed.

(** ** 2. Small facts about RT's deflate *)

(** at FINISH_STATE with another flush, deflate() answers Z_STREAM_ERROR and changes nothing *)
Lemma deflate_fin_other : forall fl t, 0 <= fl <= 5 -> fl <> Z_FINISH -> RtDeflate14.d_status t =
  RtDeflate14.FINISH_STATE ->
  RtDeflate14.deflate fl t = RtDeflate14.DfRet Base.Z_STREAM_ERROR t.
Proof.
  intros fl t Hf N S. unfold RtDeflate14.deflate.
  replace ((Z.ltb Base.Z_BLOCK fl) || (Z.ltb fl 0)) with false
    by (symmetry; apply orb_false_iff; split; apply Z.ltb_ge; unfold Base.Z_BLOCK; lia).
  rewrite S. rewrite Z.eqb_refl.
  replace (negb (Z.eqb fl Base.Z_FINISH)) with true
    by (symmetry; apply negb_true_iff, Z.eqb_neq; unfold Base.Z_FINISH, Z_FINISH in *; lia).
  reflexivity.
Qed.

Lemma mbits_zero : forall fl, fl = 0 \/ fl = 4 \/ fl = 5 -> D4dCall2.mbits fl = 0.
Proof. intros fl [-> | [-> | ->]]; reflexivity. Qed.

Lemma mcred_zero : forall fl t, D4dCall2.mbits fl = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl t = 0.
Proof. intros fl t M. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred.
  rewrite M. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_cond fl t);
  reflexivity. Qed.

(** ** 3. The next call's accounting *)

Lemma rkC_next : forall t din room,
  D4dRank.rkC (next_call_rt t din room)
  = D4dRank.rkC t + 6 * (Chunk.zlen din - Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))).
Proof.
  intros t din room. unfold D4dRank.rkC.
  change (RtDeflate14.zs_in (RtDeflate14.d_strm (next_call_rt t din room))) with din.
  change (RtDeflate14.d_ls (next_call_rt t din room)) with (RtDeflate14.d_ls t).
  change (RtDeflate14.d_ts (next_call_rt t din room)) with (RtDeflate14.d_ts t). lia.
Qed.

Lemma mcred_next : forall fl t extra room,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl (next_call_rt t
    (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room) <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl t + 336 * Chunk.zlen extra.
Proof.
  intros fl t extra room. destruct extra as [|x xs].
  - rewrite app_nil_r. change (Chunk.zlen []) with 0.
    assert (E : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl (next_call_rt t
      (RtDeflate14.zs_in (RtDeflate14.d_strm t)) room) =
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl t) by reflexivity. lia.
  - pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred_range fl
    (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ x :: xs) room)).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred_range fl t).
    assert (L : 1 <= Chunk.zlen (x :: xs)) by (unfold Chunk.zlen; cbn [length]; lia). lia.
Qed.

Lemma ob_next : forall k fl t extra room,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OBud k fl t ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_phi fl (next_call_rt t
    (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room) +
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_W - 336) * Chunk.zlen extra
    <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_budget k (next_call_rt t
      (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OBud k fl (next_call_rt t
    (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room).
Proof.
  intros k fl t extra room (O & C & V & L & P).
  assert (Le : Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) = Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t)) + Chunk.zlen extra)
    by (unfold Chunk.zlen; rewrite length_app; lia).
  assert (Lx : 0 <= Chunk.zlen extra) by (unfold Chunk.zlen; lia).
  pose proof (rkC_next t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room) as Ck. rewrite Le in Ck.
  pose proof (mcred_next fl t extra room) as Mc.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred_range fl t) as Mr.
  assert (Phi : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_phi fl (next_call_rt t
    (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room)
                = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_phi fl t -
                  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl t
                  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl (next_call_rt
                    t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room)
                  + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_W * (6 * Chunk.zlen
                    extra)).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_phi.
    change (Chunk.zlen (RtDeflate14.zs_out (RtDeflate14.d_strm (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t)
      ++ extra) room))))
      with (Chunk.zlen (RtDeflate14.zs_out (RtDeflate14.d_strm t))).
    change (D4dRank.bwT (PngModel.Trees.ts_bw (RtDeflate14.d_ts (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm
      t) ++ extra) room))))
      with (D4dRank.bwT (PngModel.Trees.ts_bw (RtDeflate14.d_ts t))).
    change (D4dCall2.rkP (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room)) with (D4dCall2.rkP
      t).
    rewrite Ck. lia. }
  assert (Bud : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_budget k (next_call_rt t
    (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room)
                = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_budget k t + 7 *
                  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_W * Chunk.zlen extra).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_budget.
    change (RtDeflate14.zs_done (RtDeflate14.d_strm (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra)
      room)))
      with (RtDeflate14.zs_done (RtDeflate14.d_strm t)).
    change (RtDeflate14.zs_in (RtDeflate14.d_strm (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra)
      room)))
      with (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra).
    rewrite Le. lia. }
  assert (First : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_phi fl (next_call_rt t
    (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room)
                  + (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_W - 336) * Chunk.zlen
                    extra
                  <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_budget k
                    (next_call_rt t (RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) room)).
  { rewrite Phi, Bud. change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_W with
    16777216 in *. lia. }
  split; [exact First|].
  split; [exact O|]. split; [rewrite Ck; lia|]. split; [exact V|]. split; [exact L|].
  change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_W with 16777216 in First. lia.
Qed.

(** the call's input count: what deflate() took plus what it left is the call's input *)
Lemma dc_sum : forall w m s t po pi din room fl, rbiG w m s t po pi -> Forall (fun b => 0 <= b < 256) din ->
  zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 -> 0 <= fl <= Z_BLOCK ->
  ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s din room fl))) +
    ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s din room fl)))
  = zlength din.
Proof.
  intros w m s t po pi din room fl (Hrel & Hm & Hbs & Hem & Hst & Hq) Hb Hdl Hroom HF5.
  assert (Hzc : DeflateSafe.dcall_wf (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room)).
  { unfold DeflateSafe.dcall_wf, DInstance.dcall. cbn [zc_strm zc_avail_out zc_input].
    rewrite (MEntryGz.map_mod_bytes din Hb).
    split; [exact (Dinv6G.dinvq6G_zok s Hq)|]. split; [lia|]. split; [lia | exact Hb]. }
  assert (HL31 : zlength (zc_input (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room)) < 2 ^ 31)
    by (unfold DInstance.dcall; cbn [zc_input]; rewrite (MEntryGz.map_mod_bytes din Hb); exact Hdl).
  assert (HA31 : zc_avail_out (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room) < 2 ^ 31)
    by (unfold DInstance.dcall; cbn [zc_avail_out]; lia).
  destruct (DJunk6G.dinvq6G_core s (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room) fl Hq Hzc HF5)
    as (_ & _ & Hna & _). cbv zeta in Hna.
  change (zlength (zc_input (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm s) din room))) with (zlength (map (fun
    v => v mod 256) din)) in Hna.
  rewrite (MEntryGz.map_mod_bytes din Hb) in Hna.
  unfold dc_res. exact Hna.
Qed.

(** ** 4. OB_CALL *)

Theorem ob_call : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutPaths.OB_PATH_B1 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutPaths.OB_PATH_B2 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutPaths.OB_PATH_FCL ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_CALL.
Proof.
  intros PB1 PB2 PFC k fl sa t extra room c t1 used made Hdm Hb Hdl Hroom H7 Hfl Hfed Hk HOB E.
  destruct Hdm as (w & m & s0 & po & pi & Hg & Hj & Hr & Ht).
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  pose proof HOB as (HO & HC & HV & HL & HP).
  destruct (ob_next k fl t extra room HOB) as (PN & OBN).
  set (din := RtDeflate14.zs_in (RtDeflate14.d_strm t) ++ extra) in *.
  assert (Lin : Chunk.zlen din = Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t)) + Chunk.zlen extra)
    by (unfold din, Chunk.zlen; rewrite length_app; lia).
  assert (Lx : 0 <= Chunk.zlen extra) by (unfold Chunk.zlen; lia).
  assert (Li : 0 <= Chunk.zlen (RtDeflate14.zs_in (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  assert (Ld : 0 <= Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t))) by (unfold Chunk.zlen; lia).
  assert (Hbd : Forall (fun b => 0 <= b < 256) din)
    by (apply Forall_app; split; [exact (zs_in_bytes _ _ _ _ Hrel) | exact Hb]).
  assert (Hdl' : zlength din < 2 ^ 31) by (unfold zlength; unfold Chunk.zlen in Hdl; lia).
  (* (c) at t, and M0's call step on the zero-junk side *)
  assert (Hc3 : RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + room + 2 ^ 17 < 2 ^ 64)
    by (apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_bound k fl t room HOB Hk);
      lia).
  pose proof Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & Done0 & _ & _ & Ti0 & To0 & _)).
  assert (Hto0 : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s0) + room + 2 ^ 17 < 2 ^
    64) by (rewrite <- To0; exact Hc3).
  assert (Hti0 : RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen din < 2 ^ 64) by (unfold rtin in Ht; rewrite
    Ht; lia).
  assert (Hm2f : m2f fl) by (unfold m2f, mk_flush, Z_NO_FLUSH, Z_FINISH; lia).
  assert (HF5 : 0 <= fl <= Z_BLOCK) by (unfold Z_BLOCK; lia).
  (* B4 (                       ): the per-call bound, from [Hdl'] *)
  assert (Hpc : Chunk.zlen din + 2 ^ 16 < 2 ^ 32)
    by (unfold zlength in Hdl'; unfold Chunk.zlen; change (2 ^ 16) with 65536; change (2 ^ 32) with 4294967296;
        change (2 ^ 31) with 2147483648 in Hdl'; lia).
  destruct (dcall_rbiG w m s0 t po pi din room fl Hg Hr Hbd Hdl' ltac:(lia) Hpc Hti0 Hto0 Hm2f) as (t1' & E' & Hr1).
  rewrite E' in E. injection E as Ec Et1 _ _. subst t1.
  (* the RT call itself *)
  pose proof E' as E2. unfold D4d14.rt_dcall14 in E2.
  change (RtSession.next_call_rt t din room) with (next_call_rt t din room) in E2.
  destruct (RtDeflate14.deflate fl (next_call_rt t din room)) as [c2 t2|] eqn:Ed.
  2:{ injection E2 as _ Et _ _. rewrite <- Et. exact HOB. }
  injection E2 as Ec2 Et2 _ _. subst t2.
  (* RT facts before the call *)
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rkI_GW_of_g w m s0 t po pi Hrel Hm
    Hem) as (Ri & Rg).
  assert (Ri' : D4dRank.rkI (next_call_rt t din room)) by exact Ri.
  assert (Rg' : D4dCall.GW (next_call_rt t din room)) by exact Rg.
  assert (Bv : 0 <= ZBitsOut.bw_valid (PngModel.Trees.ts_bw (RtDeflate14.d_ts (next_call_rt t din room))) <= 7)
    by exact (bv7 _ _ _ _ Hrel Hem).
  assert (Ra' : RtDeflate14.zs_availout (RtDeflate14.d_strm (next_call_rt t din room)) = room) by reflexivity.
  assert (Est : RtDeflate14.d_status (next_call_rt t din room) = ubsan_halts.Z.DeflateState.ds_status s0)
    by (destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Es & _); symmetry; exact Es).
  assert (Rst' : D4dCall2.rkSt (next_call_rt t din room)).
  { unfold D4dCall2.rkSt. rewrite Est. unfold st4 in Hst.
    destruct Hst as [H|[H|[H|H]]]; rewrite H; [left | right; right; left | right; right; right | right; left]; reflexivity. }
  (* FINISH_STATE with another flush: Z_STREAM_ERROR, nothing changes *)
  assert (Hfin_or : (RtDeflate14.d_status (next_call_rt t din room) = RtDeflate14.FINISH_STATE /\ fl <> Z_FINISH)
                    \/ (RtDeflate14.d_status (next_call_rt t din room) = RtDeflate14.FINISH_STATE ->
                        fl = Z_FINISH /\ RtDeflate14.ls_lookahead (RtDeflate14.d_ls (next_call_rt t din room)) = 0)).
  { destruct (Z.eq_dec (RtDeflate14.d_status (next_call_rt t din room)) RtDeflate14.FINISH_STATE) as [Fs|Fs];
      [destruct (Z.eq_dec fl Z_FINISH) as [F4|F4]|].
    - right. intros _. split; [exact F4 | exact (HL Fs)].
    - left. split; assumption.
    - right. intros X. exfalso. exact (Fs X). }
  destruct Hfin_or as [(Fs & F4) | Hfin].
  { rewrite (deflate_fin_other fl _ Hfl F4 Fs) in Ed. injection Ed as _ <-. exact OBN. }
  (* the call's rank (g-residue D4dCall2), FINISH lookahead and total_out after it *)
  destruct (D4d14Calls.call_rank14 fl (next_call_rt t din room) c2 t1' Hfl Ri' Rg' Rst' Hfin Ed)
    as (Ri1x & Cle & Ple & Tle & _).
  pose proof (DDrRT.dr_of_rbi w m s0 t po pi din room Hr ltac:(lia)) as Dr0.
  pose proof (DOutPaths14.fcl14 PFC fl (next_call_rt t din room) c2 t1' Hfl Dr0 ltac:(rewrite Ra'; lia) Ri' Rg' Rst' (proj2 Bv) Hfin Ed)
    as FCL1.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.rtout_deflate fl (next_call_rt
    t din room) c2 t1' Ri' Rg' ltac:(rewrite Ra'; lia) Ed HO) as RO1.
  (* the bridge at t1' *)
  pose proof Hr1 as (Hrel1 & Hm1 & _ & Hem1 & _ & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rkI_GW_of_g _ _ _ _ _ _ Hrel1 Hm1
    Hem1) as (Ri1 & Rg1).
  pose proof (la_nonneg _ _ _ Hm1) as La1.
  pose proof (pend_cap _ _ _ _ _ _ Hrel1 Hm1) as Cap1.
  pose proof (bv7 _ _ _ _ Hrel1 Hem1) as Bv1.
  (* the fed count after the call *)
  pose proof (dc_sum w m s0 t po pi din room fl Hr Hbd Hdl' ltac:(lia) HF5) as Sum.
  pose proof Hrel1 as (_ & _ & _ & _ & _ & (N1 & A1 & _ & _ & Sl1 & Done1 & _)).
  assert (Fed1 : Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t1')) + Chunk.zlen (RtDeflate14.zs_in
    (RtDeflate14.d_strm t1'))
                 = Chunk.zlen (RtDeflate14.zs_done (RtDeflate14.d_strm t)) + Chunk.zlen din).
  { rewrite Done1, <- Done0, <- Sl1. unfold Chunk.zlen. rewrite length_app.
    pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res
      s0 din room fl)))) 0
                  (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s0 din room
                    fl))))) as L1.
    pose proof (arr_slice_length (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res
      s0 din room fl))))
                  (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s0 din room
                    fl))))
                  (ubsan_halts.Z.DeflateState.cs_avail_in (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res s0 din room
                    fl))))) as L2.
    unfold zlength in L1, L2, Sum. lia. }
  (* the room the call used *)
  destruct (D4d14Calls.call_oi14 fl (next_call_rt t din room) c2 t1' Ri' Rg' ltac:(rewrite Ra'; lia) Ed)
    as ((mo & Emo) & _ & Ro).
  destruct (Ro ltac:(rewrite Ra'; lia)) as (Ao1 & Ao2 & Ao3).
  rewrite Ra' in Ao2, Ao3.
  change (RtDeflate14.zs_out (RtDeflate14.d_strm (next_call_rt t din room))) with (RtDeflate14.zs_out
    (RtDeflate14.d_strm t)) in Emo, Ao3.
  assert (Mo : Chunk.zlen (RtDeflate14.zs_out (RtDeflate14.d_strm t1')) = Chunk.zlen (RtDeflate14.zs_out
    (RtDeflate14.d_strm t)) + Chunk.zlen mo)
    by (rewrite Emo; unfold Chunk.zlen; rewrite length_app; lia).
  assert (Mn : 0 <= Chunk.zlen mo) by (unfold Chunk.zlen; lia).
  (* the budget after the call is the budget at the call *)
  assert (Bud1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_budget k t1' =
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_budget k (next_call_rt t din room))
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_budget; rewrite Fed1;
      reflexivity).
  split; [exact RO1|]. split; [exact (rkC_nonneg t1' Ri1 La1)|]. split; [lia|]. split; [exact FCL1|].
  rewrite Bud1.
  enough (Hph : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_phi fl t1' <=
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_phi fl (next_call_rt t din room)).
  { change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_W with 16777216 in PN. lia. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred_range fl t1') as M1.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred_range fl
    (next_call_rt t din room)) as M0.
  assert (Bw1 : D4dRank.bwT (PngModel.Trees.ts_bw (RtDeflate14.d_ts t1')) <= 8 * 131072 + 7) by (unfold D4dRank.bwT;
    lia).
  assert (Bw0 : 0 <= D4dRank.bwT (PngModel.Trees.ts_bw (RtDeflate14.d_ts (next_call_rt t din room))))
    by (unfold D4dRank.bwT, Chunk.zlen; lia).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_phi.
  change (Chunk.zlen (RtDeflate14.zs_out (RtDeflate14.d_strm (next_call_rt t din room)))) with (Chunk.zlen
    (RtDeflate14.zs_out (RtDeflate14.d_strm t))).
  rewrite Mo. change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.OB_W with 16777216.
  destruct (Z.lt_ge_cases (D4dRank.rkC t1') (D4dRank.rkC (next_call_rt t din room))) as [CA|CB].
  { (* the call lowered the work *) lia. }
  destruct (Z.lt_ge_cases (D4dCall2.rkP t1') (D4dCall2.rkP (next_call_rt t din room))) as [PA|PB].
  { (* the call lowered the phase *) lia. }
  (* the call kept both: at most one marker *)
  assert (Ce : D4dRank.rkC t1' = D4dRank.rkC (next_call_rt t din room)) by lia.
  assert (Pe : D4dCall2.rkP t1' = D4dCall2.rkP (next_call_rt t din room)) by lia.
  pose proof (Tle Ce Pe) as T1. unfold D4dRank.rkT in T1.
  change (Chunk.zlen (RtDeflate14.zs_out (RtDeflate14.d_strm (next_call_rt t din room)))) with (Chunk.zlen
    (RtDeflate14.zs_out (RtDeflate14.d_strm t))) in T1.
  rewrite Mo in T1.
  assert (Fc : (1 <= fl <= 3) \/ (fl = 0 \/ fl = 4 \/ fl = 5)) by lia.
  destruct Fc as [F13 | F045].
  2:{ rewrite (mcred_zero fl t1' (mbits_zero fl F045)), (mcred_zero fl _ (mbits_zero fl F045)).
      rewrite (mbits_zero fl F045) in T1. lia. }
  assert (Fs' : RtDeflate14.d_status (next_call_rt t din room) <> RtDeflate14.FINISH_STATE).
  { intros X. destruct (Hfin X) as (F4 & _). unfold Z_FINISH in F4. lia. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.mbits_range fl) as Mb.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_cond fl (next_call_rt t din
    room)) eqn:C0.
  2:{ (* no credit: the duplicate-flush Z_BUF_ERROR *)
      destruct (DOutPaths14.b1_14 PB1 fl (next_call_rt t din room) c2 t1' F13 ltac:(rewrite Ra'; lia) Fs' C0 Ed)
        as (T2 & O2 & _ & _ & C1).
      unfold D4dRank.rkT in T2.
      change (Chunk.zlen (RtDeflate14.zs_out (RtDeflate14.d_strm (next_call_rt t din room)))) with (Chunk.zlen
        (RtDeflate14.zs_out (RtDeflate14.d_strm t)))
        in T2, O2.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred. rewrite C0, C1.
        rewrite Mo in T2, O2. lia. }
  assert (M0e : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl (next_call_rt t
    din room) = 8 * D4dCall2.mbits fl)
    by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred; rewrite C0;
      reflexivity).
  rewrite M0e.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_cond fl t1') eqn:C1.
  2:{ assert (M1e : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl t1' = 0) by
    (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred; rewrite C1;
    reflexivity). rewrite M1e. lia. }
  assert (M1e : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred fl t1' = 8 *
    D4dCall2.mbits fl) by (unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DOutStmt.ob_mcred;
    rewrite C1; reflexivity).
  rewrite M1e.
  destruct (DOutPaths14.b2_14 PB2 fl (next_call_rt t din room) c2 t1' F13 Dr0 ltac:(rewrite Ra'; lia) Ri' Rg' Rst' Fs' (proj2 Bv) Ed Ce Pe C1)
    as [A0 | [A6 | (Teq & _)]].
  - (* the room filled: at least 7 bytes at flushes 1-3 *)
    pose proof (H7 ltac:(lia)) as R7. rewrite Ra' in *. lia.
  - (* at least 6 bytes written *)
    rewrite Ra' in A6. lia.
  - (* no bit written *)
    unfold D4dRank.rkT in Teq.
    change (Chunk.zlen (RtDeflate14.zs_out (RtDeflate14.d_strm (next_call_rt t din room)))) with (Chunk.zlen
      (RtDeflate14.zs_out (RtDeflate14.d_strm t)))
      in Teq.
    rewrite Mo in Teq. lia.
Qed.
