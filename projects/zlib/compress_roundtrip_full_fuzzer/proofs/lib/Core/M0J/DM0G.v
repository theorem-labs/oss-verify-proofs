(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DM0G — dm0 at every deflateInit2 geometry, the tops over the lower G layers (              ,           ,
    r3, NEW; r1: the junk steps are DJunk6G r1 theorems; r2: the call step is DCallRTG.dcall_rbiG and the total_in
    step DTinRTG.rtin_dcall_g; r3: the init step is DInitRTG.rbiG_init.  The ONE named premise left is the kit's
    init DD at every memLevel ([DJunk6G.DFG_DD_ALL], Z/RefDeflSafeI5b.dFg_DD once its H2 reads 1..9), and only
    [dm0G_init] reads it; [dm0G_call_all] has no premise beyond the call's own).

    [dm0G sa t]: M0J.DM0Pure's [dm0] with the geometry inside: some (w, m) with [geom_ok w m] (windowBits 9..15,
    memLevel 1..9), the junk relation [DJunk6G.DJR6G], J2's relation at RT geometry [DCallRTG.rbiG w m], and RT's
    total_in invariant.  At (15, 8) it is [dm0] (the 15 / 8 file stays as it is; the instance is DM0Pure).

    The four lower steps are Section hypotheses here, each stated word for word as the lower file must give it:
    [HJI] (DJunk6G: deflateInit2's two junks are related, at every geometry, wrap 0..2, level 0..9, strategy 0..4),
    [HRI] (DInitRTG: rbiG at deflateInit2's zero-junk state against RT's reset), [HJD] (DJunk6G.DJR6G_DEFLATE) and
    [HRC] (DCallRTG.DCALL_RBIG).  [HTN] is DTinRTG.rtin_dcall_g (built, pilot/ovl/m0g).
    The tops: [dm0G_init] (every accepted setting), [dm0G_call_all] (one harness deflate() call, every m2f flush and
    every level), and the faces [dm0G_status], [dm0G_totals], [dm0G_inv].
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.D4dLoop Core.ZL2.D4d14
  Core.ZL2.RtDeflate14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzW.DInstance.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DZero.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DTinRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DInitRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflSafeI5b.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Definition dm0G (sa : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : Prop :=
  exists w m s0 pre_out pre_in, geom_ok w m /\
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G sa s0 /\ rbiG w m s0 t pre_out
    pre_in /\ rtin t.

Section Tops.
  (** the kit: Z/RefDeflSafeI5b.dFg_DD at every memLevel (after the in-place widening) *)
  Hypothesis HDD : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DFG_DD_ALL.



  (** ** 1. deflateInit2 at every accepted setting *)
  Theorem dm0G_init : forall G wr wb9 ml lv sg, 0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
    0 <= sg <= 4 ->
    dm0G (MEntryG.dinitG G wr wb9 ml lv sg) (RtDeflate14.deflate_reset (cf_geom_g wr lv wb9 ml sg) wr).
  Proof using HDD.
    intros G wr wb9 ml lv sg Hw Hb Hm Hl Hs.
    exists wb9, ml, (MEntryG.dinitG RtM0DZero.G0 wr wb9 ml lv sg), [], [].
    split; [split; assumption|].
    split; [| split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DInitRTG.rbiG_init HDD wr
      wb9 ml lv sg Hw Hb Hm Hl Hs)
                     | apply rtin_reset]].
    unfold MEntryG.dinitG.
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G_init HDD); [exact Hw | exact
      Hb | exact Hm | exact Hl | exact Hs | cbn; lia | cbn; lia].
  Qed.

  (** ** 2. One harness deflate() call, every m2f flush and every level *)
  Theorem dm0G_call_all : forall sa t din room fl,
    dm0G sa t ->
    Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
    RtDeflate14.zs_totalin (RtDeflate14.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
    RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + room + 2 ^ 17 < 2 ^ 64 ->
    m2f fl ->
    exists t1,
      (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl
        = (snd (dc_res sa din room fl), t1, ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm
          (fst (dc_res sa din room fl))),
           ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res sa din room fl))))
      /\ dm0G (fst (dc_res sa din room fl)) t1.
  Proof.
    intros sa t din room fl (w & m & s0 & po & pi & Hg & Hj & Hr & Ht) Hb Hdl Hroom Hti Hto Hfl.
    pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G_strm sa s0 Hj) as (Es &
      Est).
    pose proof Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Ti & To & _)).
    assert (Hlt : RtDeflate14.zs_totalin (RtDeflate14.d_strm t) < 2 ^ 64).
    { rewrite Ti. pose proof (Dinv6G.dinvq6G_zok s0 Hq) as (Z1 & _). exact (proj2 Z1). }
    destruct (tin_bounds t din Ht Hlt Hti) as (_ & Hc2).
    assert (Hc1 : Chunk.zlen din + 2 ^ 16 < 2 ^ 32) by (unfold Chunk.zlen; unfold zlength in Hdl; lia).
    assert (Hto0 : ubsan_halts.Z.DeflateState.cs_total_out (ubsan_halts.Z.DeflateState.ds_strm s0) + room + 2 ^ 17 < 2 ^
      64) by (rewrite <- To; exact Hto).
    destruct (dcall_rbiG w m s0 t po pi din room fl Hg Hr Hb Hdl Hroom Hc1 Hc2 Hto0 Hfl) as (t1 & E & Hr1).
    pose proof Hj as (_ & _ & _ & Qa & _).
    assert (Hzc : DeflateSafe.dcall_wf (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm sa) din room)).
    { unfold DeflateSafe.dcall_wf, DInstance.dcall. cbn [zc_strm zc_avail_out zc_input].
      rewrite (MEntryGz.map_mod_bytes din Hb).
      split; [exact (Dinv6G.dinvq6G_zok sa Qa)|]. split; [lia|]. split; [lia | exact Hb]. }
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G_deflate sa s0
      (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm sa) din room) fl Hj Hzc (m2f_range fl Hfl))
      as (Erc & Estr & Hj1).
    change (DeflateState.cstrm_of_call (DInstance.dcall (ubsan_halts.Z.DeflateState.ds_strm sa) din room))
      with (DInstance.call_strm (ubsan_halts.Z.DeflateState.ds_strm sa) din room) in Erc, Estr, Hj1.
    rewrite Es in Erc, Estr, Hj1.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DTinRTG.rtin_dcall_g w m s0 t po pi
      din room fl _ t1 _ _
                  Hrel Hm Hem ltac:(lia) Ht E) as Ht1.
    unfold dc_res in *. rewrite Es.
    rewrite Erc, Estr.
    exists t1. split; [exact E|].
    exists w, m, (fst (ubsan_halts.Z.Deflate.deflate_core (ubsan_halts.Z.DeflateState.set_strm s0 (DInstance.call_strm
      (ubsan_halts.Z.DeflateState.ds_strm s0) din room)) fl)),
      (po ++ ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm s0)),
      (pi ++ arr_slice (ubsan_halts.Z.DeflateState.cs_input (ubsan_halts.Z.DeflateState.ds_strm s0)) 0
        (ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm s0))).
    split; [exact Hg|]. split; [exact Hj1|]. split; [exact Hr1 | exact Ht1].
  Qed.
End Tops.

(** ** 3. What deflateEnd and the counters read, and D6's walk invariant (no lower step needed) *)
Lemma dm0G_status : forall sa t, dm0G sa t -> ubsan_halts.Z.DeflateState.ds_status sa = RtDeflate14.d_status t.
Proof.
  intros sa t (w & m & s0 & po & pi & _ & Hj & (Hrel & _) & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G_strm sa s0 Hj) as (_ & Est).
    destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Es & _).
  rewrite Est. exact Es.
Qed.

Lemma dm0G_totals : forall sa t, dm0G sa t ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_total_in
    (ubsan_halts.Z.DeflateState.ds_strm sa)
  /\ RtDeflate14.zs_totalout (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm sa).
Proof.
  intros sa t (w & m & s0 & po & pi & _ & Hj & (Hrel & _) & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DJR6G_strm sa s0 Hj) as (Es & _).
  destruct Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Ti & To & _)).
  rewrite Es. exact (conj Ti To).
Qed.

Lemma dm0G_inv : forall sa t, dm0G sa t -> Dinv6G.dinvq6G sa.
Proof. intros sa t (w & m & s0 & po & pi & _ & (_ & _ & _ & Qa & _) & _). exact Qa. Qed.

Lemma dm0G_geom : forall sa t, dm0G sa t -> exists w m, geom_ok w m /\ rt_bi_g w m t.
Proof. intros sa t (w & m & s0 & po & pi & Hg & _ & (_ & Hm & _) & _). exists w, m. exact (conj Hg Hm). Qed.
