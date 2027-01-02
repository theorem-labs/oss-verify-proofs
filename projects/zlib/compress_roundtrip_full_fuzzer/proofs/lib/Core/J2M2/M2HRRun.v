(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * J2M2.M2HRRun — the ledgers of one call's walk, as one bundle (       ,           ; M2 at the huff / rle
      classes)

    [WRun g wrap slid s evs slid' s']: the events [evs] a walk from [s] to [s'] wrote, with the ledgers             's
    M2Open.[m2_open_w_after] reads: each event's EvOk at the end state, none final, the output ledger (EvChain), the
    input ledger (done grows, done ++ in conserved), the tiling (EvTile from [slid + block_start]) and the tree
                A fill writes no event ([wrun_fill]); a fill before a walk changes none of its ledgers
    ([wrun_pre]); two walks with nothing read between them compose ([wrun_app]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream Core.Spec.PngModel.Deflate
  Core.Spec.PngModel.Trees Core.Spec.PngModel.CresChain Core.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.SwWin Core.SwFill Core.SwTally
  Core.SwChain Core.SwInv Core.SwEv Core.SwStep Core.ZRTreeState Core.DfArm Core.SwLit.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Definition WRun (g : DeflGeom) (wrap slid : Z) (s : DSt) (evs : list FlushEv) (slid' : Z) (s' : DSt) : Prop :=
  Forall (EvOk g wrap (zs_done (d_strm s'))) evs
  /\ Forall (fun ev => fe_last ev = 0) evs
  /\ EvChain evs (ts_bw (d_ts s)) (zs_out (d_strm s)) (zs_availout (d_strm s))
                 (ts_bw (d_ts s')) (zs_out (d_strm s')) (zs_availout (d_strm s'))
  /\ (exists nd, zs_done (d_strm s') = zs_done (d_strm s) ++ nd)
  /\ zs_done (d_strm s') ++ zs_in (d_strm s') = zs_done (d_strm s) ++ zs_in (d_strm s)
  /\ EvTile evs (slid + ls_blockstart (d_ls s)) (slid' + ls_blockstart (d_ls s'))
  /\ (0 < dg_level g -> DfSnap (d_ts s) ->
      DfSnap (d_ts s') /\ Forall (fun ev => DfSnap (d_ts (fe_s ev))) evs)
  (* D1b (mmap-port): D2's window clause on the events' tokens *)
  /\ Forall (fun ev => Forall (WinOkTok (dg_max_dist g)) (fe_toks ev)) evs
  (* D3 (a) (mmap-port): every event's stored span fits 16 bits (SwLit.SpanOk) *)
  /\ Forall SpanOk evs.

(** What the huff / rle proofs read of the fast walk's side facts besides [matchavail = 0]: a short match length.
    The proof holds for DfSide before and after             's r2 (prevlen < 3, matchlen < 3). *)
Lemma dfside_ml : forall l, DfSide l -> ls_matchlen l < MIN_MATCH.
Proof. intros l H. unfold DfSide, MIN_MATCH in *. lia. Qed.

(** A fill: no event. *)
Lemma wrun_fill : forall g wrap slid slid' s sf,
  StepPres g slid slid' (d_ls s) (d_ls sf) (d_strm s) (d_strm sf) -> d_ts sf = d_ts s ->
  WRun g wrap slid s [] slid' sf.
Proof.
  intros g wrap slid slid' s sf HSP Ets.
  split; [constructor|]. split; [constructor|].
  split; [cbn [EvChain]; rewrite Ets; split; [reflexivity|];
          split; [exact (sp_out _ _ _ _ _ _ _ HSP) | exact (sp_avout _ _ _ _ _ _ _ HSP)]|].
  split; [exact (sp_donex _ _ _ _ _ _ _ HSP)|].
  split; [exact (sp_cons _ _ _ _ _ _ _ HSP)|].
  split; [cbn [EvTile]; exact (sp_bs _ _ _ _ _ _ _ HSP)|].
  split; [|split; constructor].
  intros _ H. rewrite Ets. split; [exact H | constructor].
Qed.

(** A fill, then a walk. *)
Lemma wrun_pre : forall g wrap slid slid1 s sf evs slid' s',
  StepPres g slid slid1 (d_ls s) (d_ls sf) (d_strm s) (d_strm sf) -> d_ts sf = d_ts s ->
  WRun g wrap slid1 sf evs slid' s' -> WRun g wrap slid s evs slid' s'.
Proof.
  intros g wrap slid slid1 s sf evs slid' s' HSP Ets (HO & H0 & HCh & Hdnx & Hcons & HT & Hsn & HWe & HSp).
  split; [exact HO|]. split; [exact H0|].
  split; [rewrite <- Ets, <- (sp_out _ _ _ _ _ _ _ HSP), <- (sp_avout _ _ _ _ _ _ _ HSP); exact HCh|].
  split.
  { destruct (sp_donex _ _ _ _ _ _ _ HSP) as (nd1 & E1). destruct Hdnx as (nd2 & E2).
    exists (nd1 ++ nd2). rewrite E2, E1, app_assoc. reflexivity. }
  split; [rewrite Hcons; exact (sp_cons _ _ _ _ _ _ _ HSP)|].
  split; [rewrite <- (sp_bs _ _ _ _ _ _ _ HSP); exact HT|].
  split; [|exact (conj HWe HSp)].
  intros Hlv Hs. rewrite <- Ets in Hs. exact (Hsn Hlv Hs).
Qed.

(** Two walks, the second reading no new input. *)
Lemma wrun_app : forall g wrap slid slid1 slid2 s s1 s2 evs1 evs2,
  WRun g wrap slid s evs1 slid1 s1 -> WRun g wrap slid1 s1 evs2 slid2 s2 ->
  zs_done (d_strm s2) = zs_done (d_strm s1) ->
  WRun g wrap slid s (evs1 ++ evs2) slid2 s2.
Proof.
  intros g wrap slid slid1 slid2 s s1 s2 evs1 evs2 (HO1 & H01 & HCh1 & Hdnx1 & Hcons1 & HT1 & Hsn1 & HWe1 & HSp1)
         (HO2 & H02 & HCh2 & Hdnx2 & Hcons2 & HT2 & Hsn2 & HWe2 & HSp2) Edn.
  split; [apply Forall_app; split; [rewrite Edn; exact HO1 | exact HO2]|].
  split; [apply Forall_app; split; assumption|].
  split; [exact (evchain_app _ _ _ _ _ _ _ _ _ _ _ HCh1 HCh2)|].
  split; [rewrite Edn; exact Hdnx1|].
  split; [rewrite Hcons2; exact Hcons1|].
  split; [exact (evtile_app _ _ _ _ _ HT1 HT2)|].
  split; [|split; apply Forall_app; split; assumption].
  intros Hlv Hs. destruct (Hsn1 Hlv Hs) as (Hs1 & HF1). destruct (Hsn2 Hlv Hs1) as (Hs2 & HF2).
  split; [exact Hs2 | apply Forall_app; split; assumption].
Qed.
