(*         P2-E13: J6U/InflHdNameM.v ported to the plain image by renames (                  ), then P patches. *)
(* E13 remainder (          ): NAME with a gz_header, the model: InflHdComM's hname_like cases at flag 2048 on the name
   buffer, then state->length := 0, mode := COMMENT and harm_COMMENT (the fall-through), or leave. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzComMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdHcrcMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdComMp.
Import ListNotations.
Local Open Scope Z_scope.

Section N.
  Variables (s : inflate_state) (c : icall) (r : iregs) (g : gz_header) (H : Z).
  Hypothesis HH : H <> 0.

  Lemma harm_NAME_skip_h : Z.land (is_flags s) 2048 = 0 ->
    harm_NAME (mkW (iset_head s H) c r, g)
    = harm_COMMENT (mkW (iset_head (iset_mode (iset_length s 0) COMMENT) H) c r, gzh_set_name g None).
  Proof.
    intros Hf. unfold harm_NAME at 1. unfold hbind at 1.
    rewrite (hname_like_skip_h s c r g H HH 2048 gzh_name gzh_name_max gzh_set_name Hf). cbv beta iota.
    unfold hbind, hus, hlift. rewrite us_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota.
    rewrite ih_length, ih_mode. reflexivity.
  Qed.

  Lemma harm_NAME_dry_h : Z.land (is_flags s) 2048 <> 0 -> ir_have r = 0 ->
    harm_NAME (mkW (iset_head s H) c r, g) = HLeave (whd (mkW s c r) H, g).
  Proof.
    intros Hf Hh. unfold harm_NAME at 1. unfold hbind at 1.
    rewrite (hname_like_dry_h s c r g H 2048 gzh_name gzh_name_max gzh_set_name Hf Hh). reflexivity.
  Qed.

  Lemma harm_NAME_scan_h : forall copy len len' buf', Z.land (is_flags s) 2048 <> 0 -> ir_have r <> 0 ->
    scan_store (ic_input c) (ir_next r) (ir_have r) true (is_length s) (gzh_name g) (gzh_name_max g) = (copy, len, len', buf') ->
    harm_NAME (mkW (iset_head s H) c r, g)
    = if negb (len =? 0) then HLeave (whd (mkW (cm_s1 (iset_length s len') c r copy) c (cm_r1 r copy)) H, gzh_set_name g buf')
      else harm_COMMENT (mkW (iset_head (iset_mode (iset_length (cm_s1 (iset_length s len') c r copy) 0) COMMENT) H) c
                              (cm_r1 r copy), gzh_set_name g buf').
  Proof.
    intros copy len len' buf' Hf Hh Hsc. unfold harm_NAME at 1. unfold hbind at 1.
    rewrite (hname_like_scan_h s c r g H HH 2048 gzh_name gzh_name_max gzh_set_name copy len len' buf' Hf Hh Hsc).
    destruct (len =? 0); cbn [negb]; cbv beta iota; [| reflexivity].
    unfold hbind, hus, hlift, whd. cbn [w_s w_c w_r]. rewrite us_eq. cbv beta iota. rewrite set_mode_eq. cbv beta iota.
    rewrite ih_length, ih_mode. reflexivity.
  Qed.
End N.
