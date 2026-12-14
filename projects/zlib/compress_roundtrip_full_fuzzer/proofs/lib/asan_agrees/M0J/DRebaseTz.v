(*                           (          s1, round B of the 1.4 top): rt14 REPLACE of live M0J/DRebaseTz.v; the only
   change: dm0w_call_sh takes the 1.4 RD shift premise M0J/DShiftE14.RD_SHIFT_CALL14 (DRebaseStmt rt14 states DM0W_CALL
   at D4d14.rt_dcall14 RtDeflate14.deflate); edits marked [14]. *)
(** * M0J.DRebaseTz — W3 rebasing: DM0_TZ PROVED (              ,           , r0; r1: at EVERY geometry,
      over M0J.DM0Pure r2's dm0 = dm0G, with the G pieces DJR6G / INVG / dinvq6G / rbiG at (w, m)): M0 survives zeroing both output
      totals, so dm0 gives dm0w, and one harness call keeps dm0w with no output-total premise given the two shift
      theorems.

    Every piece of [dm0] is moved by the tree's own set_strm kit or by conversion:
    - DJR6: DeflateTaintCore.DQ_set_strm (the two states share their stream), DeflateTaintRel.INV_set_strm,
      dinvq6 by RefDeflSafeI1.DD_set_strm / Dp6_pat.PATG6_set_strm / QZ_Core.QZ_strm and the zstrm range at 0;
    - rbi: the five stream-free dst_rel clusters by conversion (as MEntry.m_*_strm), strm_rel with both totals 0,
      rt_bi_g by DMatchDefsG.mt_inv_g_frame, bs_inv by conversion, em_core_bl_w by IRelCallE.em_inv_set_strm_g
      (its room bound only shrinks), st4 by conversion;
    - rtin by conversion.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallR2 asan_agrees.Bridge.IRelCallL0
  asan_agrees.Bridge.IRelCallM5T asan_agrees.Bridge.IRelCallF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge Require IRelCallE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateTaintRel DeflateTaintCore RefDeflSafeI1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzDA Require QZ_Core.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4dLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2D6.Dp6_pat.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0Pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DShiftStmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DShiftE14.   (* [14] *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Z.DeflateTaintRelG asan_agrees.Z.DeflateTaintCoreG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRTG.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module TR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateTaintRel expanded *)
(* kitfix4 alias stage: Module TC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateTaintCore expanded *)
(* kitfix4 alias stage: Module TRG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateTaintRelG expanded *)
(* kitfix4 alias stage: Module TCG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateTaintCoreG expanded *)

(** ** 1. The S5 side *)

Lemma dinvq6G_tz : forall x, Dinv6G.dinvq6G x -> Dinv6G.dinvq6G (tz x).
Proof.
  intros x ((Dd & Pg & Zk) & Q). unfold tz.
  split; [split; [|split]|].
  - exact (RefDeflSafeI1.DD_set_strm x _ Dd).
  - exact (ZL2D6.Dp6_pat.PATG6_set_strm x _ Pg).
  - destruct Zk as (Z1 & Z2 & Z3 & Z4). split; [exact Z1|]. split; [cbn; lia|]. split; [exact Z3 | exact Z4].
  - exact (QZ_Core.QZ_strm x _ Q).
Qed.

Lemma INVG_tz : forall x, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Z.DeflateTaintRelG.INVG x -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Z.DeflateTaintRelG.INVG (tz x).
Proof.
  intros x I. unfold tz.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Z.DeflateTaintRelG.INVG_set_strm x (DS.cset_total_out (DS.ds_strm x) 0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Z.DeflateTaintRelG.ig_ain _ I) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Z.DeflateTaintRelG.ig_aout _ I) I).
Qed.

Lemma DJR6G_tz : forall sa s0, DJunk6G.DJR6G sa s0 -> DJunk6G.DJR6G (tz sa) (tz s0).
Proof.
  intros sa s0 Hj. destruct (DJunk6G.DJR6G_strm sa s0 Hj) as (Es & _).
  destruct Hj as (Dq & Ia & I0 & Qa & Q0).
  split; [|split; [exact (INVG_tz sa Ia)|split; [exact (INVG_tz s0 I0)|split; [exact (dinvq6G_tz sa Qa)|exact (dinvq6G_tz s0 Q0)]]]].
  unfold tz. rewrite Es. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateTaintCoreG.DQ_set_strmG sa s0 _ Dq).
Qed.

Lemma em_inv_w_tz : forall z, em_inv_w z -> em_inv_w (tz z).
Proof.
  intros z H. pose proof H as (C & _).
  pose proof (ecw_tout _ C) as T0. pose proof (ecw_aout _ C) as A0. pose proof (ecw_room _ C) as R0.
  unfold tz. apply (IRelCallE.em_inv_set_strm_g z _ H).
  - reflexivity.
  - cbn. lia.
  - exact A0.
  - cbn [DS.cs_total_out DS.cset_total_out DS.cs_avail_out]. lia.
Qed.

Lemma em_core_b_w_tz : forall s, em_core_b_w s -> em_core_b_w (tz s).
Proof.
  intros s [C Q]. constructor; [|exact Q].
  exact (em_inv_w_tz _ C).
Qed.

Lemma em_core_bl_w_tz : forall s, em_core_bl_w s -> em_core_bl_w (tz s).
Proof.
  intros s [H|[L C Sy B]].
  - left. exact (em_core_b_w_tz s H).
  - right. constructor; [exact L | exact (em_core_b_w_tz _ C) | exact Sy | exact B].
Qed.

(** ** 2. The RT side *)

Lemma mt_inv_g_tzR : forall w m u, mt_inv_g w m u -> mt_inv_g w m (tzR u).
Proof.
  intros w m u H. apply (mt_inv_g_frame w m u (tzR u)); [reflexivity..|exact H].
Qed.

Lemma mt_inv_g_tzR_wrap : forall w m u, mt_inv_g w m (RD.setD_wrap (- RD.d_wrap u) u) ->
  mt_inv_g w m (RD.setD_wrap (- RD.d_wrap (tzR u)) (tzR u)).
Proof.
  intros w m u H. apply (mt_inv_g_frame w m (RD.setD_wrap (- RD.d_wrap u) u)); [reflexivity..|exact H].
Qed.

Lemma mt0_inv_g_tzR : forall w m u, mt0_inv_g w m u -> mt0_inv_g w m (tzR u).
Proof.
  intros w m u [A B C D E F G I J]. constructor; try assumption.
  apply (mt_inv_g_frame w m (rt_idle u)); [reflexivity..|exact C].
Qed.

Lemma tzR_wrap : forall u, RD.setD_wrap (- RD.d_wrap (tzR u)) (tzR u) = tzR (RD.setD_wrap (- RD.d_wrap u) u).
Proof. intros u. destruct u; destruct d_strm; reflexivity. Qed.

Lemma rt_bi_g_tzR : forall w m u, rt_bi_g w m u -> rt_bi_g w m (tzR u).
Proof.
  intros w m u [[[H|H] L]|[H|H]].
  - left. split; [left; exact (mt_inv_g_tzR w m u H) | exact L].
  - left. split; [right | exact L].
    destruct H as (A & B & C & D). split; [exact A|]. split; [exact B|]. split; [exact C|].
    exact (mt_inv_g_tzR_wrap w m u D).
  - right; left. exact (mt0_inv_g_tzR w m u H).
  - right; right. destruct H as (A & B & C & D). split; [exact A|]. split; [exact B|]. split; [exact C|].
    rewrite tzR_wrap. exact (mt0_inv_g_tzR w m _ D).
Qed.

(** ** 3. rbi and dm0 *)

Lemma strm_rel_tz : forall s t po pi, strm_rel s t po pi -> strm_rel (tz s) (tzR t) po pi.
Proof.
  intros s t po pi (A & B & C & D & E & F & G & H & Ti & To & Ad & Dt).
  exact (conj A (conj B (conj C (conj D (conj E (conj F (conj G (conj H (conj Ti (conj eq_refl (conj Ad Dt))))))))))).
Qed.

Lemma rbiG_tz : forall w m s t po pi, rbiG w m s t po pi -> rbiG w m (tz s) (tzR t) po pi.
Proof.
  intros w m s t po pi ((Hg & Hl & Hb & Hs & Ht & Hm) & Hr & Hbs & Hem & Hst & Hq).
  split; [split; [exact Hg|split; [exact Hl|split; [exact Hb|split; [exact Hs|split; [exact Ht|]]]]]|].
  - exact (strm_rel_tz s t po pi Hm).
  - split; [exact (rt_bi_g_tzR w m t Hr)|]. split; [exact Hbs|]. split; [exact (em_core_bl_w_tz s Hem)|].
    split; [exact Hst | exact (dinvq6G_tz s Hq)].
Qed.

Theorem dm0_tz : DM0_TZ.
Proof.
  intros sa t (w & m & s0 & po & pi & Hg & Hj & Hr & Ht).
  exists w, m, (tz s0), po, pi. split; [exact Hg|]. split; [exact (DJR6G_tz sa s0 Hj)|].
  split; [exact (rbiG_tz w m s0 t po pi Hr) | exact Ht].
Qed.

(** ** 4. The consequences *)

Corollary dm0_dm0w_proved : forall sa t, dm0 sa t -> dm0w sa t.
Proof. exact (dm0_dm0w dm0_tz). Qed.

Corollary dm0w_call_sh : DShiftE14.RD_SHIFT_CALL14 -> DS_CORE_SHIFT -> DM0W_CALL.   (* [14] *)
Proof. exact (dm0w_call_of dm0_tz). Qed.
