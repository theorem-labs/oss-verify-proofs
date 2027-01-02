(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (          s1, round B of the 1.4 top): rt14 REPLACE of live M0J/DM0Call64.v md5
   87fb45f3be1f3d21a477a14ae370bd22: the harness call is the 1.4 one, D4d14.rt_dcall14 RtDeflate14.deflate, the one
   M0J.DCallRTG.dcall_rbiG and M0J.DTinRTG.rtin_dcall_g state at 1.4 (        m0j14).  At live text the statement named
   D4dLoop.rt_dcall, so exact E asked Rocq to convert the 1.3.1 deflate into the 1.4 twin (the likely cause of the
   900 s TIMEOUT of round A).  Edits marked [14]. *)
(** * M0J.DM0Call64 — M0's call step with the 2^64 total bounds only (              ,           , r0, NEW;
    unit-d        (a), the file-mode deflate arm).

    [dm0G_call_all64]: M0J.DM0G's [dm0G_call_all] with its input premise
    [zs_totalin mod 2^64 + |din| < 2^32] replaced by the one fact the step reads from it,
    [zs_totalin + |din| < 2^64] (S5's 64-bit total_in does not wrap during the call).  The output premise
    [zs_totalout + room + 2^17 < 2^64] is the bridge's own (dcall_rbiG).  Every geometry, every m2f flush and level.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Bridge.DMatch.MEntryGz
  Core.Bridge.DMatch.MEntryG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4d14 Core.ZL2.RtDeflate14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzW.DInstance.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTinRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DM0G.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Theorem dm0G_call_all64 : forall sa t din room fl,
  dm0G sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) + Chunk.zlen din < 2 ^ 64 ->
  RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f fl ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl   (* [14] *)
      = (snd (dc_res sa din room fl), t1, ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst
        (dc_res sa din room fl))),
         ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res sa din room fl))))
    /\ dm0G (fst (dc_res sa din room fl)) t1.
Proof.
  intros sa t din room fl (w & m & s0 & po & pi & Hg & Hj & Hr & Ht) Hb Hdl Hroom Hc2 Hto Hfl.
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G_strm sa s0 Hj) as (Es &
    Est).
  pose proof Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Ti & To & _)).
  assert (Hc1 : Chunk.zlen din + 2 ^ 16 < 2 ^ 32) by (unfold Chunk.zlen; unfold zlength in Hdl; lia).
  assert (Hto0 : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s0) + room + 2 ^ 17 < 2 ^
    64) by (rewrite <- To; exact Hto).
  destruct (dcall_rbiG w m s0 t po pi din room fl Hg Hr Hb Hdl Hroom Hc1 Hc2 Hto0 Hfl) as (t1 & E & Hr1).
  pose proof Hj as (_ & _ & _ & Qa & _).
  assert (Hzc : DeflateSafe.dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzW.DInstance.dcall
    (ubsan_halts.Z.DeflateState.ds_strm sa) din room)).
  { unfold DeflateSafe.dcall_wf, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzW.DInstance.dcall. cbn
    [zc_strm zc_avail_out zc_input].
    rewrite (MEntryGz.map_mod_bytes din Hb).
    split; [exact (Dinv6G.dinvq6G_zok sa Qa)|]. split; [lia|]. split; [lia | exact Hb]. }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G_deflate sa s0
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzW.DInstance.dcall
    (ubsan_halts.Z.DeflateState.ds_strm sa) din room) fl Hj Hzc (m2f_range fl Hfl))
    as (Erc & Estr & Hj1).
  change (DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzW.DInstance.dcall
    (ubsan_halts.Z.DeflateState.ds_strm sa) din room))
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzW.DInstance.call_strm
      (ubsan_halts.Z.DeflateState.ds_strm sa) din room) in Erc, Estr, Hj1.
  rewrite Es in Erc, Estr, Hj1.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rtin_dcall_g w m s0 t po pi din
    room fl _ t1 _ _
                Hrel Hm Hem ltac:(lia) Ht E) as Ht1.
  unfold dc_res in *. rewrite Es.
  rewrite Erc, Estr.
  exists t1. split; [exact E|].
  exists w, m, (fst (ubsan_halts.Z.Deflate.deflate_core (ubsan_halts.Z.DeflateState.set_strm s0
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.GzW.DInstance.call_strm
    (ubsan_halts.Z.DeflateState.ds_strm s0) din room)) fl)),
    (po ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s0)),
    (pi ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s0)) 0
      (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s0))).
  split; [exact Hg|]. split; [exact Hj1|]. split; [exact Hr1 | exact Ht1].
Qed.
