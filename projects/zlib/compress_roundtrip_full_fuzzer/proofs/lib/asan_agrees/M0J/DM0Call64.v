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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefsG DEmitDefsG2 DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Bridge.IRelArr asan_agrees.Bridge.IRelDefl asan_agrees.Bridge.IRelCall asan_agrees.Bridge.IRelCallC asan_agrees.Bridge.IRelCallR2 asan_agrees.Bridge.IRelCallL0
  asan_agrees.Bridge.IRelCallM5T.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DEmit Require Import DEmitDefs BrTopDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MEntryGz MEntryG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4dLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4d14 RtDeflate14.   (* [14] *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW Require DInstance.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRTG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0G.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module DJ6G' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G expanded *)
(* kitfix4 alias stage: Module DIn' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance expanded *)

Theorem dm0G_call_all64 : forall sa t din room fl,
  dm0G sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen din < 2 ^ 64 ->
  RD.zs_totalout (RD.d_strm t) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f fl ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl   (* [14] *)
      = (snd (dc_res sa din room fl), t1, DS.cs_next_in (DS.ds_strm (fst (dc_res sa din room fl))),
         DS.cs_output (DS.ds_strm (fst (dc_res sa din room fl))))
    /\ dm0G (fst (dc_res sa din room fl)) t1.
Proof.
  intros sa t din room fl (w & m & s0 & po & pi & Hg & Hj & Hr & Ht) Hb Hdl Hroom Hc2 Hto Hfl.
  pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DJR6G_strm sa s0 Hj) as (Es & Est).
  pose proof Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Ti & To & _)).
  assert (Hc1 : Chunk.zlen din + 2 ^ 16 < 2 ^ 32) by (unfold Chunk.zlen; unfold zlength in Hdl; lia).
  assert (Hto0 : DS.cs_total_out (DS.ds_strm s0) + room + 2 ^ 17 < 2 ^ 64) by (rewrite <- To; exact Hto).
  destruct (dcall_rbiG w m s0 t po pi din room fl Hg Hr Hb Hdl Hroom Hc1 Hc2 Hto0 Hfl) as (t1 & E & Hr1).
  pose proof Hj as (_ & _ & _ & Qa & _).
  assert (Hzc : DeflateSafe.dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (DS.ds_strm sa) din room)).
  { unfold DeflateSafe.dcall_wf, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall. cbn [zc_strm zc_avail_out zc_input].
    rewrite (MEntryGz.map_mod_bytes din Hb).
    split; [exact (Dinv6G.dinvq6G_zok sa Qa)|]. split; [lia|]. split; [lia | exact Hb]. }
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DJR6G_deflate sa s0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (DS.ds_strm sa) din room) fl Hj Hzc (m2f_range fl Hfl))
    as (Erc & Estr & Hj1).
  change (DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (DS.ds_strm sa) din room))
    with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm (DS.ds_strm sa) din room) in Erc, Estr, Hj1.
  rewrite Es in Erc, Estr, Hj1.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.rtin_dcall_g w m s0 t po pi din room fl _ t1 _ _
                Hrel Hm Hem ltac:(lia) Ht E) as Ht1.
  unfold dc_res in *. rewrite Es.
  rewrite Erc, Estr.
  exists t1. split; [exact E|].
  exists w, m, (fst (SDfl.deflate_core (DS.set_strm s0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm (DS.ds_strm s0) din room)) fl)),
    (po ++ DS.cs_output (DS.ds_strm s0)),
    (pi ++ arr_slice (DS.cs_input (DS.ds_strm s0)) 0 (DS.cs_next_in (DS.ds_strm s0))).
  split; [exact Hg|]. split; [exact Hj1|]. split; [exact Hr1 | exact Ht1].
Qed.
