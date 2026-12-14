(*              B2b (memory level 1): generated copy of live                  with the lit_bufsize floor at 128 (                    ; B2a's copy had 512,       's 256); every Require of the 45-file cone points to its LB copy; proofs unchanged except the overlay discharge. *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState plain_halts.Z.DeflateOverlayLB asan_agrees.Z.OverlayBlock asan_agrees.Z.OverlayFacts asan_agrees.Z.OverlayLarge plain_halts.Z.OverlayGlueLB asan_agrees.Z.OverlayHoldCert asan_agrees.Z.OverlayHoldCert2 asan_agrees.Z.OverlayHoldCert3.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Theorem overlay_core_proof : OVERLAY_CORE.
Proof.
  apply OVERLAY_CORE_from_bound. intros s b OP OK.
  pose proof (op_lbs _ OP) as R.
  destruct (op_lbs2 _ OP) as (k & Ek).
  destruct (Z_le_gt_dec 1456 (ds_lit_bufsize s)) as [Hl|Hl].
  - exact (overlay_bound_large b (ds_lit_bufsize s) OK ltac:(lia)).
  - (* a power of two in 128..1455 is 128, 256, 512 or 1024 *)
    assert (Hk : ds_lit_bufsize s = 128 \/ ds_lit_bufsize s = 256 \/ ds_lit_bufsize s = 512 \/ ds_lit_bufsize s = 1024).
    { rewrite Ek in R, Hl |- *. destruct (Z_lt_le_dec k 0) as [Kn|Kn]; [rewrite Z.pow_neg_r in R by lia; lia|].
      destruct (Z_le_gt_dec k 6) as [K6|K6].
      { pose proof (Z.pow_le_mono_r 2 k 6 ltac:(lia) K6). change (2 ^ 6) with 64 in *. lia. }
      destruct (Z_le_gt_dec 11 k) as [K11|K11].
      { pose proof (Z.pow_le_mono_r 2 11 k ltac:(lia) K11). change (2 ^ 11) with 2048 in *. lia. }
      assert (k = 7 \/ k = 8 \/ k = 9 \/ k = 10) as [-> | [-> | [-> | ->]]] by lia;
        [left | right; left | right; right; left | right; right; right]; reflexivity. }
    destruct Hk as [E|[E|[E|E]]]; rewrite E in OK |- *;
      [exact (overlay_bound_128 b OK) | exact (overlay_bound_256 b OK) | exact (overlay_bound_512 b OK)
      | exact (overlay_bound_1024 b OK)].
Qed.
