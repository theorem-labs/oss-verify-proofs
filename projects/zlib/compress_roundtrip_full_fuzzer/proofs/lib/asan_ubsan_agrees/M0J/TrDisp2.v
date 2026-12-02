(* unit-d           , M0 inflate / route (A) phase (b): dispatch of the two models commutes with the translation at
   every state, given chk_ok when the mode is CHECK (TrCheck). *)

From Stdlib Require Import ZArith List Bool.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrAM
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrArms1 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrDisp
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrCheck.
Open Scope Z_scope.

Local Notation idu := (fun x : unit => x).

Lemma tr_dispatch : forall iv flush w, (ZS.is_mode (ZS.w_s w) = ZS.CHECK -> chk_ok w) ->
  trAR idu (ZA.dispatch iv flush w) = SA.dispatch (trIV iv) flush (trW w).
Proof.
  intros iv flush w HC. destruct (Z.eq_dec (ZS.is_mode (ZS.w_s w)) ZS.CHECK) as [E|E]; [| exact (tr_dispatch_nc iv flush w E)].
  pose proof (HC E) as HP. destruct w as [s c r]. cbn [ZS.w_s] in E.
  unfold ZA.dispatch, SA.dispatch, ZS.abind, SS.abind, ZS.gs, SS.gs. cbn [trW ZS.w_s SS.w_s]. cbv beta zeta.
  rewrite tr_is_mode. modes_to_Z. rewrite E. cbv iota beta. exact (tr_arm_CHECK_c _ HP).
Qed.
