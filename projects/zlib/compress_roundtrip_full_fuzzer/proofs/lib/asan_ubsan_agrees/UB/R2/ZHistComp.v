(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistComp — layer 2's relation composes (pc-inflate,           ; Z1's S2)

    [relh_trans]: if [y] is [u] with [u]'s first [a1] input bytes and [b1] output bytes moved into the past, and [u]
    is [v] with [a2] / [b2] moved, then [y] is [v] with [a1 + a2] / [b1 + b2] moved. Three side conditions:
    - [u]'s window does not drop history [y] still keeps (it holds all of [v]'s, or it is at least [y]'s size);
    - the two check updates compose (one of them is empty, or the check is the CRC: [flags <> 0]);
    - [v]'s first [b2] output bytes are bytes (the CRC composition's premise). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma patch_patch : forall s t r, patch (patch s t) r = patch s r.
Proof. intros s t r. destruct s, t, r. reflexivity. Qed.

Theorem relh_trans : forall a1 b1 a2 b2 y u v, RelH a1 b1 y u -> RelH a2 b2 u v ->
  (is_whave (w_s v) + b2 <= is_wsize (w_s u) \/ is_wsize (w_s y) <= is_wsize (w_s u)) ->
  (b1 = 0 \/ b2 = 0 \/ is_flags (w_s v) <> 0) ->
  (forall i, 0 <= i < b2 -> 0 <= arr_get (ic_outbuf (w_c v)) i < 256) ->
  RelH (a1 + a2) (b1 + b2) y v.
Proof.
  intros a1 b1 a2 b2 y u v R1 R2 HW HF OB.
  destruct R1 as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  destruct R2 as [Ss Snx Shv Spt Slf Shd Sbt Sin Sou Srt Sip Sob Sol Sms Swh Swi Sck Stt Sto Sa Sb Snh].
  assert (Wr : is_wrap (w_s u) = is_wrap (w_s v)) by (rewrite Ss; reflexivity).
  assert (Fl : is_flags (w_s u) = is_flags (w_s v)) by (rewrite Ss; reflexivity).
  constructor.
  - transitivity (patch (w_s u) (w_s y)); [exact Rs|]. rewrite Ss. apply patch_patch.
  - lia.
  - congruence.
  - lia.
  - congruence.
  - congruence.
  - congruence.
  - lia.
  - lia.
  - congruence.
  - intros i Hi. rewrite (Rip i Hi). replace (i + (a1 + a2)) with (i + a1 + a2) by lia. apply Sip. lia.
  - intros j Hj. rewrite (Rob j Hj). replace (j + (b1 + b2)) with (j + b1 + b2) by lia. apply Sob. lia.
  - lia.
  - congruence.
  - rewrite Rwh, Swh. lia.
  - intros d Hd. rewrite (Rwi d Hd). unfold hbyte. destruct (Z.leb_spec d b1) as [D1|D1].
    + destruct (Z.leb_spec d (b1 + b2)) as [D2|D2]; [| lia].
      rewrite (Sob (b1 - d) ltac:(lia)). f_equal. lia.
    + assert (Hd' : 1 <= d - b1 <= is_whave (w_s u)) by lia.
      rewrite (Swi (d - b1) Hd'). unfold hbyte.
      destruct (Z.leb_spec (d - b1) b2) as [D3|D3]; destruct (Z.leb_spec d (b1 + b2)) as [D4|D4]; try lia.
      * f_equal. lia.
      * f_equal. lia.
  - rewrite Rck, Sck, Wr, (upd_flags (w_s u) (w_s v) _ _ Fl).
    destruct (negb (Z.land (is_wrap (w_s v)) 4 =? 0)) eqn:W4; cbn [andb]; [| reflexivity].
    destruct (Z.eqb_spec b1 0) as [B1|B1]; destruct (Z.eqb_spec b2 0) as [B2|B2];
      destruct (Z.eqb_spec (b1 + b2) 0) as [B12|B12]; cbn [negb]; try lia.
    (* both empty: closed by lia (the two sides are the same check) *)
    + subst b1. rewrite Z.add_0_l. reflexivity.
    + subst b2. rewrite (slice_shift (ic_outbuf (w_c u)) (ic_outbuf (w_c v)) 0 0 b1) by (try exact Sob; lia).
      rewrite !Z.add_0_r. reflexivity.
    + destruct HF as [HF | [HF | HF]]; [contradiction | contradiction |].
      rewrite !(upd_crc (w_s v) _ _ HF).
      rewrite icrc32_upd_app by (apply slice_bytes; [lia | intros i Hi; apply OB; lia]).
      rewrite (slice_shift (ic_outbuf (w_c u)) (ic_outbuf (w_c v)) b2 0 b1) by (try exact Sob; lia).
      rewrite <- slice_split by lia. f_equal. f_equal. lia.
  - rewrite Rtt, Stt, wrap64_add_l. f_equal. lia.
  - rewrite Rto, Sto, wrap64_add_l. f_equal. lia.
  - lia.
  - lia.
  - exact Rnh.
Qed.

(** After CHECK's accounting the check and total are equal; the composition needs only the window side condition. *)
Theorem relhc_trans : forall a1 b1 a2 b2 y u v, RelHC a1 b1 y u -> RelHC a2 b2 u v ->
  (is_whave (w_s v) + b2 <= is_wsize (w_s u) \/ is_wsize (w_s y) <= is_wsize (w_s u)) ->
  RelHC (a1 + a2) (b1 + b2) y v.
Proof.
  intros a1 b1 a2 b2 y u v R1 R2 HW.
  destruct R1 as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rck Rtt Rto Ra Rb Rnh].
  destruct R2 as [Ss Snx Shv Spt Slf Shd Sbt Sin Sou Srt Sip Sob Sol Sms Sck Stt Sto Sa Sb Snh].
  constructor.
  - transitivity (patch (w_s u) (w_s y)); [exact Rs|]. rewrite Ss. apply patch_patch.
  - lia.
  - congruence.
  - lia.
  - congruence.
  - congruence.
  - congruence.
  - lia.
  - congruence.
  - congruence.
  - intros i Hi. rewrite (Rip i Hi). replace (i + (a1 + a2)) with (i + a1 + a2) by lia. apply Sip. lia.
  - intros j Hj. rewrite (Rob j Hj). replace (j + (b1 + b2)) with (j + b1 + b2) by lia. apply Sob. lia.
  - lia.
  - congruence.
  - congruence.
  - congruence.
  - congruence.
  - lia.
  - lia.
  - exact Rnh.
Qed.

(** A [RelH] pair in which both runs have done their accounting ([out = left]) moved no output ([b = 0]), so it is
    also a [RelHC] pair. *)
Lemma relh_hc_acct : forall a b y u, RelH a b y u ->
  ir_out (w_r y) = ir_left (w_r y) -> ir_out (w_r u) = ir_left (w_r u) -> 0 <= is_total (w_s u) < 2 ^ 64 ->
  b = 0 /\ RelHC a b y u.
Proof.
  intros a b y u R Oy Ou Ht.
  destruct R as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (B0 : b = 0) by lia. subst b. split; [reflexivity|].
  constructor; try assumption.
  all: first [ lia | (rewrite Rck, Z.eqb_refl; cbn [negb]; rewrite andb_false_r; reflexivity)
             | (rewrite Rtt, Z.add_0_r; apply wrap64_id; exact Ht) | (rewrite Rto, Z.add_0_r, wrap64_idem_ck; reflexivity) ].
Qed.

End RtBudS.
