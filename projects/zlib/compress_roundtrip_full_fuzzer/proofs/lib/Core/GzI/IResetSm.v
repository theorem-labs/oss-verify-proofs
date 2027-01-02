(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IResetSm — GzI/IRepS's [smodS] across inflateReset (          , gzio H1d D4 core change 4; image-free, so
      the plain and the ASan bridge share it)

    UI and WCL by        's GzI/IResetM ([ui_reset], [wcl_reset]); the reset sets bits to 0; LXSw keeps the old
    wrap and wbits clauses, and mode HEAD, flags -1 and havedict 0 make the other four hold. *)

From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface
  ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateCarDef.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRepS Core.GzI.IResetM.
Local Open Scope Z_scope.

Lemma smodS_reset : forall iv s (z : zstrm), iv_aux iv = true -> inflateStateCheck s = false ->
  smodS s -> smodS (rk_upd (rw_upd s)).
Proof.
  intros iv s z AX CK (UIs & WCLs & _ & LX).
  split; [exact (ui_reset iv s z AX CK UIs)|].
  split; [exact (wcl_reset s WCLs)|].
  split; [rkp; lia|].
  unfold InflateCarDef.LXSw in *. rkp. rwp.
  destruct LX as (L1 & L2 & _ & _ & _ & _).
  split; [exact L1|].
  split; [destruct L2 as [(W0 & _) | W8]; [left; split; [exact W0| left; reflexivity]| right; exact W8]|].
  split; [right; left; split; [reflexivity| left; reflexivity]|].
  split; [left; reflexivity|].
  split; [split; intros H; exfalso; revert H; unfold HEAD, LENEXT, DIST; lia|].
  intros H; exfalso; revert H; unfold HEAD, FLAGS; lia.
Qed.

(** the check the reset's model equation needs, from [smodS] *)
Lemma check_of_smodS : forall s, smodS s -> inflateStateCheck s = false.
Proof.
  intros s (((SR & _) & _) & _). destruct SR as (M & _). unfold inflateStateCheck. apply Bool.orb_false_iff.
  split; apply Z.ltb_ge; lia.
Qed.
