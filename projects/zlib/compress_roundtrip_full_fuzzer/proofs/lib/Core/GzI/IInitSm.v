(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IInitSm — the new half of GzI/IRepS's [smodS] (core change 4,                /         bits <= 39 and
      InflateCarDef.LXSw) at inflateInit2's model state [fst (init31 j)] (       , gzio H1d D2p; image-free).
    UI and WCL are GzI/IInitS's [ui_init31] / [wcl_init31].  The reset sets bits 0, mode HEAD, flags -1 and havedict 0,
    and init31's pre-state has wrap 6 and wbits 15, so every LXSw clause is a concrete check.  Stated over a variable
    state first ([lxs_rr]) so no two record-update chains are compared. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface
  ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateCarDef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IResetM Core.GzI.IRealS
  Core.GzI.IInitS.
Local Open Scope Z_scope.

Lemma lxs_rr : forall X, is_wrap X = 6 -> is_wbits X = 15 ->
  is_bits (rk_upd (rw_upd X)) <= 39 /\ InflateCarDef.LXSw (rk_upd (rw_upd X)).
Proof.
  intros X W6 B15.
  split; [rkp; lia|].
  unfold InflateCarDef.LXSw. rkp. rwp.
  split; [lia|].
  split; [right; lia|].
  split; [right; left; split; [reflexivity| left; reflexivity]|].
  split; [left; reflexivity|].
  split; [split; intros H; exfalso; revert H; unfold HEAD, LENEXT, DIST; lia|].
  intros H; exfalso; revert H; unfold HEAD, FLAGS; lia.
Qed.

Lemma lxs_init31 : forall j, is_bits (fst (init31 j)) <= 39 /\ InflateCarDef.LXSw (fst (init31 j)).
Proof.
  intros j. pose proof (init31_facts j) as (W6 & _ & _ & B15 & _).
  rewrite init31_eq. exact (lxs_rr (init31_pre j) W6 B15).
Qed.
