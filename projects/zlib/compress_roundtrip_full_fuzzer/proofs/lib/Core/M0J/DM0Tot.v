(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DM0Tot — M0 deflate: one harness deflate() call moves the two totals by exactly what it took and wrote
    (r1             at EVERY geometry, over M0J.DM0Pure r2's dm0 = dm0G; the proof is r0's of M0J.DM0TotG)
    (              ,           , r0, NEW; unit-d        ask for the rt_deflate arm,            first).

    [dm0_call_tot]: under [DM0Pure.dm0_call_all]'s own premises, after
    [(D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl = (rc, t1, used, made)],
    - [zs_totalin t1 = zs_totalin t + used] and
    - [zs_totalout t1 = zs_totalout t + zlen made], with no mod (the call's bounds rule out a wrap).
    Route: [DCallRT.dcall_rbi_all] fixes the call's result and gives [rbi] at t1 with the moved pre_out / pre_in.
    Input: [DTinRT.rtin] at t and t1 (total_in = |done|) and [strm_rel]'s done = pre_in ++ the consumed slice, at
    both states.  Output: [strm_rel]'s out = pre_out ++ S5 output at both states, and [RtDeflate14Facts.call_ot]'s TT over
    the RT call (total_out - |out| is kept).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtDeflate14Facts.   (* [fb14] the 29 RT
  facts at the twin *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.Trees Core.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.IRelArr Core.Bridge.IRelDefl
  Core.Bridge.IRelCall Core.Bridge.IRelCallC Core.Bridge.IRelCallR2 Core.Bridge.IRelCallL0 Core.Bridge.IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefs
  Core.Bridge.DEmit.BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryGz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dRank Core.ZL2.D4dCall
  Core.ZL2.D4dTot Core.ZL2.D4dTot3 Core.ZL2.D4dLoop Core.ZL2.D4d14 Core.ZL2.RtDeflate14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DM0Pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTinRTG.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Lemma zlen_app_tot : forall (a b : list Z), Chunk.zlen (a ++ b) = Chunk.zlen a + Chunk.zlen b.
Proof. intros a b. unfold Chunk.zlen. rewrite length_app. lia. Qed.

Lemma zlen_slice_tot : forall (a : arr) n, 0 <= n -> Chunk.zlen (arr_slice a 0 n) = n.
Proof. intros a n Hn. pose proof (arr_slice_length a 0 n) as L. unfold zlength in L. unfold Chunk.zlen. lia. Qed.

Theorem dm0_call_tot : forall sa t din room fl rc t1 used made,
  dm0 sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
  RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f fl ->
  (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl = (rc, t1, used, made) ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t1) = RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + used
  /\ RtDeflate14.zs_totalout (RtDeflate14.d_strm t1) = RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + Chunk.zlen made.
Proof.
  intros sa t din room fl rc t1 used made (w & m & s0 & po & pi & Hg & Hj & Hr & Ht) Hb Hdl Hroom Hti Hto Hfl E.
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  pose proof Hrel as (_ & _ & _ & _ & _ & (Nn0 & Na0 & Nl0 & _ & Sl0 & Dn0 & Out0 & _ & Ti0 & To0 & _)).
  assert (Hlt : RtDeflate14.zs_totalin (RtDeflate14.d_strm t) < 2 ^ 64).
  { rewrite Ti0. pose proof (Dinv6G.dinvq6G_zok s0 Hq) as (Z1 & _). exact (proj2 Z1). }
  destruct (tin_bounds t din Ht Hlt Hti) as (_ & Hc2).
  assert (Hc1 : Chunk.zlen din + 2 ^ 16 < 2 ^ 32) by (unfold Chunk.zlen; unfold zlength in Hdl; lia).
  assert (Hto0 : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s0) + room + 2 ^ 17 < 2 ^
    64) by (rewrite <- To0; exact Hto).
  destruct (dcall_rbiG w m s0 t po pi din room fl Hg Hr Hb Hdl Hroom Hc1 Hc2 Hto0 Hfl) as (t1' & E' & Hr1).
  rewrite E' in E. injection E as Erc Et1 Eu Em. subst t1 used made.
  pose proof Hr1 as (Hrel1 & Hm1 & _ & Hem1 & _).
  pose proof Hrel1 as (_ & _ & _ & _ & _ & (Nn1 & Na1 & Nl1 & _ & Sl1 & Dn1 & Out1 & _ & Ti1 & To1 & _)).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rtin_dcall_g w m s0 t po pi din
    room fl _ t1' _ _ Hrel Hm Hem ltac:(lia) Ht E') as Ht1.
  split.
  - unfold rtin in Ht, Ht1. rewrite Ht1, Ht, Dn1, Dn0.
    rewrite !zlen_app_tot, !zlen_slice_tot by lia. lia.
  - destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rkI_GW_of_g w m s0 t po pi Hrel
    Hm Hem) as (Hi & Hgw).
    pose proof E' as E0. unfold D4d14.rt_dcall14 in E0.
    change (RtSession.next_call_rt t din room) with (next_call_rt t din room) in E0.
    destruct (RtDeflate14.deflate fl (next_call_rt t din room)) as [c t1''|] eqn:Ed.
    + injection E0 as _ Et _ _. subst t1''.
      destruct (RtDeflate14Facts.call_ot fl (next_call_rt t din room) c t1' Hi Hgw ltac:(cbn; lia) Ed) as (_ & T).
      destruct (T ltac:(cbn; lia)) as (To & _).
      change (RtDeflate14.zs_totalout (RtDeflate14.d_strm (next_call_rt t din room))) with (RtDeflate14.zs_totalout
        (RtDeflate14.d_strm t)) in To.
      change (RtDeflate14.zs_out (RtDeflate14.d_strm (next_call_rt t din room))) with (RtDeflate14.zs_out
        (RtDeflate14.d_strm t)) in To.
      rewrite Out1, Out0 in To. rewrite <- app_assoc in To. rewrite !zlen_app_tot in To. lia.
    + injection E0 as _ Et _ Emd. rewrite <- Et, <- Emd. unfold Chunk.zlen. cbn [length Z.of_nat]. lia.
Qed.
