(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * Bridge.IRelCallM5B — J2-M5 at             's [bs_inv] (            ,           )

    IRelCallM5T's section [M5Bs] at [bsI := RtParamsBs.bs_inv]: block_done dispatch returns have no pending literal
    by the second half of [RtDeflate14Facts.bs_dispatch] (bd_sym at the dispatch return,                       item 1),
    and set_last_flush, flush_pending and the two headers keep [bs_inv] (they leave cfg, ls and sym_next alone).
    WAITS on RtParamsBs's build (            's rbs2 timed out at 1800 s); nothing here is new proof work.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.MLz
  Core.Bridge.DMatch.DMatchDefsG Core.Bridge.DMatch.MChainW Core.Bridge.DMatch.MFill1 Core.Bridge.DMatch.MFill2
  Core.Bridge.DMatch.MFill3 Core.Bridge.DMatch.MFill4 Core.Bridge.DMatch.MLm2 Core.Bridge.DMatch.MLm3
  Core.Bridge.DMatch.MFast1 Core.Bridge.DMatch.MFast2 Core.Bridge.DMatch.MFast3 Core.Bridge.DMatch.MFast4
  Core.Bridge.DMatch.MFast5 Core.Bridge.DMatch.MFast6 Core.Bridge.DMatch.MFast7 Core.Bridge.DMatch.MLazy1
  Core.Bridge.DMatch.MLazy2 Core.Bridge.DMatch.MLazy3 Core.Bridge.DMatch.MLazy4 Core.Bridge.DMatch.MLazy5
  Core.Bridge.DMatch.MLazy6 Core.Bridge.DMatch.MHuff Core.Bridge.DMatch.MRle Core.Bridge.DMatch.DMatchIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelCallCF
  Core.Bridge.IRelCallCH Core.Bridge.IRelCallCS Core.Bridge.IRelCallM5P.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.B1Coro3Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState
  ubsan_halts.Z.DeflateLz ubsan_halts.Z.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.S5Fields Core.Bridge.BrFlush Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallE
  Core.Bridge.IRelCallH Core.Bridge.IRelCallB Core.Bridge.IRelCallF Core.Bridge.IRelCallD Core.Bridge.IRelCallT
  Core.Bridge.IRelCallR2 Core.Bridge.IRelCallM5R Core.Bridge.IRelCallM5D Core.Bridge.IRelCallHG
  Core.Bridge.IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrDFlush Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DEmit.BrDeflate
  Core.Bridge.DEmit.BrDeflateGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtParamsBs Core.RtParamsBsD.
Import ListNotations.
Local Open Scope Z_scope.

(** [bs_inv] reads only cfg, ls and sym_next. *)
Lemma bs_inv_same : forall a b, RtDeflate14.d_cfg b = RtDeflate14.d_cfg a -> RtDeflate14.d_ls b = RtDeflate14.d_ls a ->
  PngModel.Trees.ts_symnext (RtDeflate14.d_ts b) = PngModel.Trees.ts_symnext (RtDeflate14.d_ts a) -> RtParamsBs.bs_inv a
    -> RtParamsBs.bs_inv b.
Proof.
  intros a b C L N. apply RtParamsBsD.bs_inv_frame;
    [exact C | rewrite L; reflexivity | rewrite L; reflexivity | rewrite L; reflexivity | exact N].
Qed.

Lemma bs_inv_lastflush : forall f t, RtParamsBs.bs_inv t -> RtParamsBs.bs_inv (RtDeflate14.setD_lastflush f t).
Proof. intros f t. apply bs_inv_same; reflexivity. Qed.

Lemma bs_inv_fp : forall t, RtParamsBs.bs_inv t -> RtParamsBs.bs_inv (RtDeflate14.flush_pending t).
Proof.
  intros t. destruct (rt_flush_pending_frame t) as (R1 & _ & _ & _ & R5 & _).
  apply bs_inv_same; [exact R1 | exact R5 | apply RtParamsBs.sn_fp].
Qed.

Lemma bs_inv_zhdr : forall t, RtParamsBs.bs_inv t -> RtParamsBs.bs_inv (RtDeflate14.flush_pending
  (RtDeflate14.zlib_header t)).
Proof.
  intros t. destruct (BrDeflate.rt_hdr_frame t) as (F1 & _ & F3 & _ & _ & _ & F7).
  apply bs_inv_same; [exact F1 | exact F3 | exact F7].
Qed.

Lemma bs_inv_ghdr : forall t, RtParamsBs.bs_inv t -> RtParamsBs.bs_inv (RtDeflate14.flush_pending
  (RtDeflate14.gzip_header t)).
Proof.
  intros t. destruct (BrDeflateGz.rt_gzhdr_frame t) as (F1 & _ & F3 & _ & _ & _ & F7).
  apply bs_inv_same; [exact F1 | exact F3 | exact F7].
Qed.

(** bd_sym at the dispatch return (            's [bs_dispatch], second half). *)
Lemma bs_disp_ma_bs : forall flush t sa, RtParamsBs.bs_inv t -> RtDeflate14.dispatch flush t = (RtDeflate14.BlockDone,
  sa) ->
  RtDeflate14.ls_matchavail (RtDeflate14.d_ls sa) = 0.
Proof.
  intros flush t sa H E. destruct (RtDeflate14Facts.bs_dispatch flush t H) as [_ B].
  rewrite E in B. cbn [fst snd] in B. exact (proj2 (B eq_refl)).
Qed.

(** J2-M5 at the six flushes, levels 1-9, with [bs_inv] carried by RT's between-call relation (rt_bi). *)
(** J2-M5 at the six flushes, levels 1-9, with [bs_inv] carried by RT's between-call relation rt_bi_g. *)
Definition M5_call_bs_g (w m : Z) : Prop := M5_call_r2_g RtParamsBs.bs_inv w m.

Definition M5_call_bs : Prop := M5_call_r2 RtParamsBs.bs_inv.

(** B3 (raw, wrap 0): INIT_STATE's move to BUSY_STATE writes only the status. *)
Lemma bs_inv_status_g : forall t, RtParamsBs.bs_inv t -> RtParamsBs.bs_inv (RtDeflate14.setD_status
  RtDeflate14.BUSY_STATE t).
Proof. intros t. apply bs_inv_same; reflexivity. Qed.
Theorem m5_call_bs_g : forall w m, em_pairs_w (2 ^ (m + 6)) -> (M5_call_bs_g w m).
Proof.
  intros w m EP.
  exact (m5_call_r2_g RtParamsBs.bs_inv bs_disp_ma_bs bs_inv_lastflush bs_inv_fp bs_inv_zhdr bs_inv_ghdr
           bs_inv_status_g w m EP).
Qed.
(* Proved directly: its proof is one line, the instance of m5_call_r2, so there is nothing to share. *)
Theorem m5_call_bs : M5_call_bs.
Proof.
  exact (m5_call_r2 RtParamsBs.bs_inv bs_disp_ma_bs bs_inv_lastflush bs_inv_fp bs_inv_zhdr bs_inv_ghdr).
Qed.
