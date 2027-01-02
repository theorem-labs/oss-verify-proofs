(** * DU/Zc/ZcU2DtOkU: U2_DT PROVED (unit-d; the row              opened at       ). uncompress2's continuation after
    inflateInit_ runs the same from the init's stream with any data_type: the loop runs the same up to the data_type of
    its final stream (ZcU2DtBlind2U.hloop_dt), and what follows the loop reads total_out and frees the blocks only
    ([REST_dt]). The equation holds at any hooks and needs none of U2_DT's premises. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate Uncompr GzHeader
     InflateHead HarnessFacts.
Import -(notations) ZIface InflateState Inflate Uncompr GzHeader InflateHead HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeqApi.
From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2LiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2TopModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcU2DtRunU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtBlind2U.
Import ListNotations.
Open Scope Z_scope.

(** inflateEnd's result is dropped, and its frees do not read the stream *)
Lemma inflateEnd_drop : forall {St B} (hk : zhooks St) s z1 z2 (K : SM St B),
  sbind (inflateEnd_m hk s (mkZCall [] 0 z1)) (fun _ => K) = sbind (inflateEnd_m hk s (mkZCall [] 0 z2)) (fun _ => K).
Proof.
  intros St B hk s z1 z2 K. unfold inflateEnd_m. destruct (inflateStateCheck s); [reflexivity|].
  rewrite !sbind_assoc. reflexivity.
Qed.

(** what follows the loop does not read data_type *)
Lemma REST_dt : forall dl n (hk : zhooks zghost) x d g,
  ZcU2TopModelU.REST_hm dl n hk (ZcU2DtBlind2U.u2dt x d) g = ZcU2TopModelU.REST_hm dl n hk x g.
Proof.
  intros dl n hk x d g. rewrite !ZcU2TopModelU.REST_eq.
  change (ZcU2TopModelU.u2_res dl n (ZcU2DtBlind2U.u2dt x d)) with (ZcU2TopModelU.u2_res dl n x).
  change (u2_s (ZcU2DtBlind2U.u2dt x d)) with (u2_s x).
  rewrite (inflateEnd_drop hk (u2_s x) (u2_z (ZcU2DtBlind2U.u2dt x d)) (u2_z x)). reflexivity.
Qed.

(** the loop and REST *)
Lemma u2_m_dt : forall dl n source fuel x d (hk : zhooks zghost) g,
  ZcU2LiftU.u2_m _ (ZcU2TopModelU.REST_hm dl n) source fuel (ZcU2DtBlind2U.u2dt x d) hk g
  = ZcU2LiftU.u2_m _ (ZcU2TopModelU.REST_hm dl n) source fuel x hk g.
Proof.
  intros dl n source fuel x d hk g. unfold ZcU2LiftU.u2_m.
  destruct (ZcU2DtBlind2U.hloop_dt ivar_16 hk source fuel x d) as [E | [d' E]]; rewrite E; [reflexivity|].
  unfold ZcU2DtBlind2U.smapS. rewrite sbind_assoc. f_equal.
  extensionality y. extensionality g'. exact (REST_dt dl n hk y d' g').
Qed.

(** THE EQUATION, at any hooks *)
Theorem u2_hm2_dt : forall dl source n s r dt (hk : zhooks zghost) g,
  ZcU2TopModelU.u2_hm2 dl source n (Some s, ZcU2DtU.zr_dt r dt) hk g = ZcU2TopModelU.u2_hm2 dl source n (Some s, r) hk g.
Proof.
  intros dl source n s r dt hk g.
  (* zlib 1.4 (model move M3,                  ): the loop starts with left = dl (no       byte) *)
  exact (u2_m_dt dl n source (dl + n + 4) (mkU2 s (zr_strm r) n dl 0 0 0 [] Z_OK) dt hk g).
Qed.

(** U2_DT, the named hypothesis of ZcU2MainU / ZcU2MainP *)
Theorem u2_dt_ok : ZcU2DtRunU.U2_DT.
Proof. intros CI UI dl source n s r dt g. intros. apply u2_hm2_dt. Qed.
