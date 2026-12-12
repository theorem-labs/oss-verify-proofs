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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4dLoop D4d14 RtDeflate14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW Require DInstance.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DZero.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.M0J.Dinv6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRTG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DInitRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require RefDeflSafeI5b.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module MEG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.
Module MZ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DZero.
(* kitfix4 alias stage: Module DJ6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G expanded *)
Module DIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.
(* kitfix4 alias stage: Module SI5b := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI5b expanded *)

Definition dm0G (sa : DS.deflate_state) (t : RD.DSt) : Prop :=
  exists w m s0 pre_out pre_in, geom_ok w m /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DJR6G sa s0 /\ rbiG w m s0 t pre_out pre_in /\ rtin t.

Section Tops.
  (** the kit: Z/RefDeflSafeI5b.dFg_DD at every memLevel (after the in-place widening) *)
  Hypothesis HDD : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DFG_DD_ALL.



  (** ** 1. deflateInit2 at every accepted setting *)
  Theorem dm0G_init : forall G wr wb9 ml lv sg, 0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
    0 <= sg <= 4 ->
    dm0G (MEG.dinitG G wr wb9 ml lv sg) (RD.deflate_reset (cf_geom_g wr lv wb9 ml sg) wr).
  Proof using HDD.
    intros G wr wb9 ml lv sg Hw Hb Hm Hl Hs.
    exists wb9, ml, (MEG.dinitG MZ.G0 wr wb9 ml lv sg), [], [].
    split; [split; assumption|].
    split; [| split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DInitRTG.rbiG_init HDD wr wb9 ml lv sg Hw Hb Hm Hl Hs)
                     | apply rtin_reset]].
    unfold MEG.dinitG.
    apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DJR6G_init HDD); [exact Hw | exact Hb | exact Hm | exact Hl | exact Hs | cbn; lia | cbn; lia].
  Qed.

  (** ** 2. One harness deflate() call, every m2f flush and every level *)
  Theorem dm0G_call_all : forall sa t din room fl,
    dm0G sa t ->
    Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
    RD.zs_totalin (RD.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
    RD.zs_totalout (RD.d_strm t) + room + 2 ^ 17 < 2 ^ 64 ->
    m2f fl ->
    exists t1,
      (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl
        = (snd (dc_res sa din room fl), t1, DS.cs_next_in (DS.ds_strm (fst (dc_res sa din room fl))),
           DS.cs_output (DS.ds_strm (fst (dc_res sa din room fl))))
      /\ dm0G (fst (dc_res sa din room fl)) t1.
  Proof.
    intros sa t din room fl (w & m & s0 & po & pi & Hg & Hj & Hr & Ht) Hb Hdl Hroom Hti Hto Hfl.
    pose proof Hr as (Hrel & Hm & Hbs & Hem & Hst & Hq).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DJR6G_strm sa s0 Hj) as (Es & Est).
    pose proof Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Ti & To & _)).
    assert (Hlt : RD.zs_totalin (RD.d_strm t) < 2 ^ 64).
    { rewrite Ti. pose proof (Dinv6G.dinvq6G_zok s0 Hq) as (Z1 & _). exact (proj2 Z1). }
    destruct (tin_bounds t din Ht Hlt Hti) as (_ & Hc2).
    assert (Hc1 : Chunk.zlen din + 2 ^ 16 < 2 ^ 32) by (unfold Chunk.zlen; unfold zlength in Hdl; lia).
    assert (Hto0 : DS.cs_total_out (DS.ds_strm s0) + room + 2 ^ 17 < 2 ^ 64) by (rewrite <- To; exact Hto).
    destruct (dcall_rbiG w m s0 t po pi din room fl Hg Hr Hb Hdl Hroom Hc1 Hc2 Hto0 Hfl) as (t1 & E & Hr1).
    pose proof Hj as (_ & _ & _ & Qa & _).
    assert (Hzc : DeflateSafe.dcall_wf (DIn.dcall (DS.ds_strm sa) din room)).
    { unfold DeflateSafe.dcall_wf, DIn.dcall. cbn [zc_strm zc_avail_out zc_input].
      rewrite (MEntryGz.map_mod_bytes din Hb).
      split; [exact (Dinv6G.dinvq6G_zok sa Qa)|]. split; [lia|]. split; [lia | exact Hb]. }
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DJR6G_deflate sa s0 (DIn.dcall (DS.ds_strm sa) din room) fl Hj Hzc (m2f_range fl Hfl))
      as (Erc & Estr & Hj1).
    change (DeflateState.cstrm_of_call (DIn.dcall (DS.ds_strm sa) din room))
      with (DIn.call_strm (DS.ds_strm sa) din room) in Erc, Estr, Hj1.
    rewrite Es in Erc, Estr, Hj1.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DTinRTG.rtin_dcall_g w m s0 t po pi din room fl _ t1 _ _
                  Hrel Hm Hem ltac:(lia) Ht E) as Ht1.
    unfold dc_res in *. rewrite Es.
    rewrite Erc, Estr.
    exists t1. split; [exact E|].
    exists w, m, (fst (SDfl.deflate_core (DS.set_strm s0 (DIn.call_strm (DS.ds_strm s0) din room)) fl)),
      (po ++ DS.cs_output (DS.ds_strm s0)),
      (pi ++ arr_slice (DS.cs_input (DS.ds_strm s0)) 0 (DS.cs_next_in (DS.ds_strm s0))).
    split; [exact Hg|]. split; [exact Hj1|]. split; [exact Hr1 | exact Ht1].
  Qed.
End Tops.

(** ** 3. What deflateEnd and the counters read, and D6's walk invariant (no lower step needed) *)
Lemma dm0G_status : forall sa t, dm0G sa t -> DS.ds_status sa = RD.d_status t.
Proof.
  intros sa t (w & m & s0 & po & pi & _ & Hj & (Hrel & _) & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DJR6G_strm sa s0 Hj) as (_ & Est). destruct (dst_rel_geom _ _ _ _ Hrel) as (_ & Es & _).
  rewrite Est. exact Es.
Qed.

Lemma dm0G_totals : forall sa t, dm0G sa t ->
  RD.zs_totalin (RD.d_strm t) = DS.cs_total_in (DS.ds_strm sa)
  /\ RD.zs_totalout (RD.d_strm t) = DS.cs_total_out (DS.ds_strm sa).
Proof.
  intros sa t (w & m & s0 & po & pi & _ & Hj & (Hrel & _) & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DJR6G_strm sa s0 Hj) as (Es & _).
  destruct Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Ti & To & _)).
  rewrite Es. exact (conj Ti To).
Qed.

Lemma dm0G_inv : forall sa t, dm0G sa t -> Dinv6G.dinvq6G sa.
Proof. intros sa t (w & m & s0 & po & pi & _ & (_ & _ & _ & Qa & _) & _). exact Qa. Qed.

Lemma dm0G_geom : forall sa t, dm0G sa t -> exists w m, geom_ok w m /\ rt_bi_g w m t.
Proof. intros sa t (w & m & s0 & po & pi & Hg & _ & (_ & Hm & _) & _). exists w, m. exact (conj Hg Hm). Qed.
