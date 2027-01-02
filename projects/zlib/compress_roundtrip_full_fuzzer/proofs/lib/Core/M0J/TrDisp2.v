(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d           , M0 inflate / route (A) phase (b): dispatch of the two models commutes with the translation at
   every state, given chk_ok when the mode is CHECK (TrCheck). *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrAM
  Core.M0J.TrArms0 Core.M0J.TrArms1 Core.M0J.TrDisp Core.M0J.TrCheck.
Open Scope Z_scope.

Local Notation idu := (fun x : unit => x).

Lemma tr_dispatch : forall iv flush w, (ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s w) =
  ubsan_halts.Z.InflateState.CHECK -> chk_ok w) ->
  trAR idu (ubsan_halts.Z.InflateArms.dispatch iv flush w) = ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch (trIV iv)
    flush (trW w).
Proof.
  intros iv flush w HC. destruct (Z.eq_dec (ubsan_halts.Z.InflateState.is_mode (ubsan_halts.Z.InflateState.w_s w))
    ubsan_halts.Z.InflateState.CHECK) as [E|E]; [| exact (tr_dispatch_nc iv flush w E)].
  pose proof (HC E) as HP. destruct w as [s c r]. cbn [ubsan_halts.Z.InflateState.w_s] in E.
  unfold ubsan_halts.Z.InflateArms.dispatch, ubsan_halts.ZlibSpec.zmodel.InflateArms.dispatch,
    ubsan_halts.Z.InflateState.abind, ubsan_halts.ZlibSpec.zmodel.InflateState.abind, ubsan_halts.Z.InflateState.gs,
    ubsan_halts.ZlibSpec.zmodel.InflateState.gs. cbn [trW ubsan_halts.Z.InflateState.w_s
    ubsan_halts.ZlibSpec.zmodel.InflateState.w_s]. cbv beta zeta.
  rewrite tr_is_mode. modes_to_Z. rewrite E. cbv iota beta. exact (tr_arm_CHECK_c _ HP).
Qed.
