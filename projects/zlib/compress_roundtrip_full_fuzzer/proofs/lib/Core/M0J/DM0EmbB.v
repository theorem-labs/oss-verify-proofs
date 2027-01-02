(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DM0EmbB — the 15 / 8 pieces of M0 embed into their G forms (              ,           , r0, NEW).

    [DQ_DQG] (the 15 / 8 junk queue relation into its G form, through DeflateTaintRelG.REL_RELG / HWI4_HWI4G at
    INV's sizes), [DJR6_DJR6G], [rbi_rbiG] (J2's r3 relation at 15 / 8 is rbiG at (15, 8)).  M0J.DM0Pure r2 reads
    them for its 15 / 8 init with NO premise; they do not read DM0Pure (r0 of M0J.DM0Emb did, for dm0_dm0G).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateTaintRel
  ubsan_halts.Z.DeflateTaintBlk ubsan_halts.Z.DeflateTaintCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Z.DeflateTaintRelG
  Core.Z.DeflateTaintBlkG Core.Z.DeflateTaintCallG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DCallRTG.
Local Open Scope Z_scope.


Lemma DQ_DQG : forall s1 s2, INV s1 -> DQ s1 s2 -> DQG s1 s2.
Proof.
  intros s1 s2 I (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH).
  exists W, C, B, bnd, ms, pm.
  split; [apply (proj1 (REL_RELG W C B bnd ms pm s1 s2 (iv_hsize _ I) (iv_wsize _ I) (iv_wmask _ I))); exact R|].
  split; [exact HW|]. split; [exact Hb|]. split; [exact HP|]. split; [exact HS|].
  unfold HWIG. rewrite (iv_wsz _ I). apply (proj1 (HWI4_HWI4G _ _ _ _)). exact HH.
Qed.

Lemma DJR6_DJR6G : forall x1 x2, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6.DJR6 x1 x2 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G x1 x2.
Proof.
  intros x1 x2 (D & I1 & I2 & Q1 & Q2).
  split; [exact (DQ_DQG x1 x2 I1 D)|].
  split; [exact (proj1 (proj1 (INV_INVG x1) I1))|].
  split; [exact (proj1 (proj1 (INV_INVG x2) I2))|].
  split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6G.dinvq6_dinvq6G x1 Q1) | exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6G.dinvq6_dinvq6G x2 Q2)].
Qed.

Lemma rbi_rbiG : forall s t po pi, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DCallRT.rbi s t po
  pi -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DCallRTG.rbiG 15 8 s t po pi.
Proof.
  intros s t po pi (Hrel & Hm & Hbs & Hem & Hst & Hq).
  split; [exact Hrel|]. split; [exact Hm|]. split; [exact Hbs|]. split; [exact Hem|]. split; [exact Hst|].
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6G.dinvq6_dinvq6G s Hq).
Qed.
