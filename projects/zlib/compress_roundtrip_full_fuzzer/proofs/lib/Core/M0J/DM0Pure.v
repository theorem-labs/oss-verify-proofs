(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * M0J.DM0Pure — M0 deflate, the pure relation and its three steps (              ,           ; r2            
    AT EVERY deflateInit2 GEOMETRY, an in-place REPLACE by M0J.DM0G's relation, same names and arities).

    [dm0 sa t] is M0J.DM0G's [dm0G sa t]: the memory's S5 deflate state [sa] (deflateInit2's malloc junk, any
    wrapper) against the harness model's RT state [t] (M1's DSt), at SOME geometry (w, m) with [geom_ok w m]
    (windowBits 9..15, memLevel 1..9): a zero-junk S5 state [s0] with the same stream and status
    ([DJunk6G.DJR6G sa s0]), J2's r3 relation at (w, m) from [s0] to [t] ([DCallRTG.rbiG w m], any earlier output /
    input), and RT's total_in invariant ([DTinRT.rtin]).
    - [dm0_init]: deflateInit2's state over ANY junk against RT's reset, at wrap 0 / 1 / 2, 15 / 8, level 0..9,
      strategy 0..4, with NO premise (the 15 / 8 pieces embed: M0J.DM0EmbB).  Every other accepted geometry is
      M0J.DM0G's [dm0G_init], whose one premise (the dwf at every memory level) the TL route pick discharges;
    - [dm0_call] / [dm0_call_all]: one harness deflate() call at every geometry (M0J.DM0G.dm0G_call_all);
    - [dm0_status] / [dm0_totals] / [dm0_inv]: deflateEnd's status, the counters, and D6's walk invariant on [sa],
      now in its every-geometry form [Dinv6G.dinvq6G] (r1 had the 15 / 8 [Dinv6.dinvq6]);
    - [dm0_inv_15_8]: r1's 15 / 8 face, [Dinv6.dinvq6 sa], at an RT state of the 15 / 8 geometry
      ([rt_bi_g 15 8 t]; unit-d        (b), for the rt_deflate arm until D6's G form).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DMatch.DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Bridge.DEmit.DEmitDefsG
  Core.Bridge.DEmit.DEmitDefsG2 Core.Bridge.DEmit.DEmitIfaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateState ubsan_halts.Z.Deflate
  ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.DeflateTaintRel
  Core.Z.DeflateTaintCallG.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DZero.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DCallRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DInitRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.DTinRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DM0EmbB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DM0G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkit_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkit_tac.slia_W5R_P_Z_dkit. (* slia pin (
  applier): winner W5R/P/Z_dkit.v *)
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Definition dm0 (sa : ubsan_halts.Z.DeflateState.deflate_state) (t : RtDeflate14.DSt) : Prop :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0G.dm0G sa t.

(** ** 1. deflateInit2 at 15 / 8 (every other geometry: M0J.DM0G.dm0G_init) *)

Theorem dm0_init : forall G w lv sg, 0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= sg <= 4 ->
  dm0 (MEntryG.dinitG G w 15 8 lv sg) (RtDeflate14.deflate_reset (cf_geom_g w lv 15 8 sg) w).
Proof.
  intros G w lv sg Hw Hl Hs.
  exists 15, 8, (MEntryG.dinitG RtM0DZero.G0 w 15 8 lv sg), [], [].
  split; [unfold geom_ok; lia|].
  split; [| split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0EmbB.rbi_rbiG _ _ _ _
    (rbi_init w lv sg Hw Hl Hs)) | apply rtin_reset]].
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0EmbB.DJR6_DJR6G. unfold MEntryG.dinitG.
  apply DJunk6.DJR6_init; [exact Hw | exact Hl | exact Hs | cbn; lia | cbn; lia].
Qed.

(** ** 2. One harness deflate() call *)

Theorem dm0_call : forall sa t din room fl,
  dm0 sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
  RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f fl -> (1 <= Chunk.dg_level (RtDeflate14.d_cfg t) \/ fl = Z_NO_FLUSH \/ fl = Z_FINISH) ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl
      = (snd (dc_res sa din room fl), t1, ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst
        (dc_res sa din room fl))),
         ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res sa din room fl))))
    /\ dm0 (fst (dc_res sa din room fl)) t1.
Proof.
  intros sa t din room fl Hd Hb Hdl Hroom Hti Hto Hfl _.
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0G.dm0G_call_all sa t din room fl Hd Hb Hdl
    Hroom Hti Hto Hfl).
Qed.

(** ** 3. What deflateEnd and the counters read, and D6's walk invariant *)

Lemma dm0_status : forall sa t, dm0 sa t -> ubsan_halts.Z.DeflateState.ds_status sa = RtDeflate14.d_status t.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0G.dm0G_status. Qed.

Lemma dm0_totals : forall sa t, dm0 sa t ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_total_in
    (ubsan_halts.Z.DeflateState.ds_strm sa)
  /\ RtDeflate14.zs_totalout (RtDeflate14.d_strm t) = ubsan_halts.Z.DeflateState.cs_total_out
    (ubsan_halts.Z.DeflateState.ds_strm sa).
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0G.dm0G_totals. Qed.

Lemma dm0_inv : forall sa t, dm0 sa t -> Dinv6G.dinvq6G sa.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0G.dm0G_inv. Qed.

(** the 15 / 8 face (unit-d        (b)): at an RT state of the 15 / 8 geometry, r1's [dm0_inv] (D6's 15 / 8 walk
    invariant, with the three sizes) *)
Lemma rt_bi_g_cfg : forall w m t, rt_bi_g w m t -> exists wr lv st, RtDeflate14.d_cfg t = cf_geom_g wr lv w m st.
Proof.
  intros w m t [[[H|(_ & _ & _ & H)] _] | [H | (_ & _ & _ & H)]].
  - do 3 eexists. exact (mtg_cfg _ _ _ H).
  - do 3 eexists. exact (mtg_cfg _ _ _ H).
  - do 3 eexists. exact (mtg_cfg _ _ _ (m0g_idle _ _ _ H)).
  - do 3 eexists. exact (mtg_cfg _ _ _ (m0g_idle _ _ _ H)).
Qed.

Lemma dm0_inv_15_8 : forall sa t, dm0 sa t -> rt_bi_g 15 8 t -> Dinv6.dinvq6 sa.
Proof.
  intros sa t Hd H8.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0G.dm0G_inv sa t Hd) as ((Dd & Pg &
    Zk) & Q).
  destruct Hd as (w & m & s0 & po & pi & _ & Hj & ((Hgeo & _) & _) & _).
  destruct (rt_bi_g_cfg 15 8 t H8) as (wr & lv & st & Ec).
  destruct Hj as (Dq & _).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Z.DeflateTaintCallG.DQ_cleanG _ _ Dq) as EC.
  assert (Ew : ubsan_halts.Z.DeflateState.ds_w_size sa = ubsan_halts.Z.DeflateState.ds_w_size s0)
    by (apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateTaintRel.clean_eq_fieldT
      ubsan_halts.Z.DeflateState.ds_w_size _ _ EC); reflexivity).
  assert (Eh : ubsan_halts.Z.DeflateState.ds_hash_size sa = ubsan_halts.Z.DeflateState.ds_hash_size s0)
    by (apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateTaintRel.clean_eq_fieldT
      ubsan_halts.Z.DeflateState.ds_hash_size _ _ EC); reflexivity).
  assert (El : ubsan_halts.Z.DeflateState.ds_lit_bufsize sa = ubsan_halts.Z.DeflateState.ds_lit_bufsize s0)
    by (apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.DeflateTaintRel.clean_eq_fieldT
      ubsan_halts.Z.DeflateState.ds_lit_bufsize _ _ EC);
        reflexivity).
  destruct Hgeo as (_ & _ & _ & Hws & _ & _ & Hhs & _ & _ & Hlb & _).
  rewrite Ec in Hws, Hhs, Hlb.
  assert (W : Chunk.dg_w_size (cf_geom_g wr lv 15 8 st) = 32768) by reflexivity.
  assert (H : Chunk.dg_hash_size (cf_geom_g wr lv 15 8 st) = 32768) by reflexivity.
  assert (L : Chunk.dg_lit_bufsize (cf_geom_g wr lv 15 8 st) = 16384) by reflexivity.
  split; [|exact Q].
  split; [exact Dd|]. split; [exact Pg|].
  split; [lia|]. split; [lia|]. split; [lia | exact Zk].
Qed.

(** ** 4. [dm0_call] at every m2f flush and every level *)
Theorem dm0_call_all : forall sa t din room fl,
  dm0 sa t ->
  Forall (fun b => 0 <= b < 256) din -> zlength din < 2 ^ 31 -> 0 < room < 2 ^ 31 ->
  RtDeflate14.zs_totalin (RtDeflate14.d_strm t) mod 2 ^ 64 + Chunk.zlen din < 2 ^ 32 ->
  RtDeflate14.zs_totalout (RtDeflate14.d_strm t) + room + 2 ^ 17 < 2 ^ 64 ->
  m2f fl ->
  exists t1,
    (D4d14.rt_dcall14 RtDeflate14.deflate) t din room fl
      = (snd (dc_res sa din room fl), t1, ubsan_halts.Z.DeflateState.cs_next_in (ubsan_halts.Z.DeflateState.ds_strm (fst
        (dc_res sa din room fl))),
         ubsan_halts.Z.DeflateState.cs_output (ubsan_halts.Z.DeflateState.ds_strm (fst (dc_res sa din room fl))))
    /\ dm0 (fst (dc_res sa din room fl)) t1.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0G.dm0G_call_all. Qed.
