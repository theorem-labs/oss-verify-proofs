(** * Z.DeflateTaintCallG — Z/DeflateTaintCall over INVG / RELG / cvG / chainG (the junk layer at every
      deflateInit2 geometry;               ,           , r0; draft by                   , then hand-fixed).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Trees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintTrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintTreesG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintRelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import GeoZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBitsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBlk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import DeflateTaintBlkG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition DQG (s1 s2 : deflate_state) : Prop :=
  exists W C B bnd ms pm,
    RELG W C B bnd ms pm s1 s2
    /\ (forall i, i < WHI s1 -> W i)
    /\ (ds_level s1 <> 0 -> bnd <= ds_strstart s1)
    /\ (forall i, ds_pending_out s1 <= i < ds_pending_out s1 + ds_pending s1 -> B i)
    /\ SYMBG B s1
    /\ HWIG s1.

Definition DCALLG (s1 s2 : deflate_state) : Prop :=
  DQG s1 s2 /\ INVG s1 /\ INVG s2 /\ dreach s1 /\ dreach s2.

Definition DEFLATE_M_RELG : Prop :=
  forall s1 s2 zc flush,
    DCALLG s1 s2 -> dcall_wf zc -> (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
    snd (deflate_m s1 zc flush) = snd (deflate_m s2 zc flush)
    /\ DCALLG (fst (deflate_m s1 zc flush)) (fst (deflate_m s2 zc flush)).

Lemma DQ_cleanG s1 s2 : DQG s1 s2 -> clean s1 = clean s2.
Proof. intros (W & C & B & bnd & ms & pm & R & _). exact (rg_clean _ _ _ _ _ _ _ _ R). Qed.

Lemma DREL_DQG s1 s2 : DRELG s1 s2 -> DQG s1 s2.
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH). exists W, C, B, bnd, ms, pm.
  split; [exact R|]. split; [exact HW|]. split; [exact Hb|]. split; [|exact (conj HS HH)].
  destruct HP as [[P1 P2]|[P1 P2]]; [rewrite P1; intros i Hi; apply P2; lia|exact P2].
Qed.
Lemma DQ_DRELG s1 s2 : DQG s1 s2 -> ds_pending s1 = 0 -> ds_pending_out s1 = 0 -> DRELG s1 s2.
Proof.
  intros (W & C & B & bnd & ms & pm & R & HW & Hb & HP & HS & HH) Hp Hpo. exists W, C, B, bnd, ms, pm.
  split; [exact R|]. split; [exact HW|]. split; [exact Hb|]. split; [left; rewrite Hp, Hpo; split; [reflexivity|intros; lia]|exact (conj HS HH)].
Qed.
