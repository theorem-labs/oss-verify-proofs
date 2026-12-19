(** * GzI.IRealSBr — IRealS's local copy of the hooked model's MEM return, against InflateHmBridge (       ; pc-inflate's
      21:44Z ruling (a))

    IRealS keeps off InflateHmBridge's closure (IRepS / P5 / A5 / K1 read it), so its denied arm uses a local copy of
    lv_pre ([IRealS.lv_preI]). This file loads both and links them:
    - [lv_preI_eq]: the copy is InflateHmBridge.lv_pre, by conversion;
    - [inflate_den_went]: [IRealS.inflate_den] is inflate_p's loop from InflateHmBridge.went, ended at a leave by the
      hooked model's denied result [InflateHmBridge.lv_fin flush w None] (the shape of InflateHmBridge.lv_denied).
           's (P5) and        's (A5) bridges Require this file where they need the link. *)

From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate
  HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
Local Open Scope Z_scope.

Lemma lv_preI_eq : forall w, lv_preI w = InflateHmBridge.lv_pre w.
Proof. reflexivity. Qed.

Lemma inflate_den_went : forall iv s zc flush, inflateStateCheck s = false ->
  inflate_den iv s zc flush =
    let '(stop, w) := inf_loop iv flush (InflateHmBridge.went s zc) in
    match stop with
    | SRet rc => (w_s w, zret_of_icall (w_c w) rc)
    | SLeave => InflateHmBridge.lv_fin flush w None
    end.
Proof.
  intros iv s zc flush Hc. unfold inflate_den. rewrite Hc. unfold InflateHmBridge.went. cbv zeta.
  destruct (inf_loop iv flush _) as [[|rc] w]; [| reflexivity].
  unfold InflateHmBridge.lv_fin. change (InflateHmBridge.lv_pre w) with (lv_preI w).
  destruct (lv_preI w); reflexivity.
Qed.
