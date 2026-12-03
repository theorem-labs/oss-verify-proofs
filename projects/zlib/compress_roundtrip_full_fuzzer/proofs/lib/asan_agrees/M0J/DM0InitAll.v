(** * M0J.DM0InitAll — M0 at EVERY deflateInit2 geometry with no premise (              ,           , r0, NEW;
               the one-line discharge of DFG_DD_ALL after the in-place dwf widening).

    [dfg_dd_all : DJunk6G.DFG_DD_ALL]: the kit's init DD at every accepted memLevel, from the widened
    Z.RefDeflSafeI5b.dFg_DD (its H2 is memLevel 1..9 after the widening window).
    [dm0G_init_all]: M0J.DM0G.dm0G_init with that premise discharged; [dm0_init_all]: the same for M0J.DM0Pure.dm0
    (= dm0G after the dm0 REPLACE, window JA).  So dm0 holds at deflateInit2_ for wrap 0..2, windowBits 9..15,
    memLevel 1..9, level 0..9, strategy 0..4, over any malloc junk.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require Import DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState RefDeflSafeI1 RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch Require MEntryG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel Require Deflate.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0Pure.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)
(* kitfix4 alias stage: Module DJ6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G expanded *)
(* kitfix4 alias stage: Module M0G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0G expanded *)
(* kitfix4 alias stage: Module M0P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0Pure expanded *)
(* kitfix4 alias stage: Module MEG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG expanded *)

Lemma dfg_dd_all : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DFG_DD_ALL.
Proof. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.DFG_DD_ALL. intros. apply dFg_DD; lia. Qed.

Theorem dm0G_init_all : forall G wr wb9 ml lv sg, 0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 <= sg <= 4 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0G.dm0G (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG G wr wb9 ml lv sg) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate.deflate_reset (cf_geom_g wr lv wb9 ml sg) wr).
Proof. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0G.dm0G_init dfg_dd_all). Qed.

Theorem dm0_init_all : forall G wr wb9 ml lv sg, 0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 <= sg <= 4 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DM0Pure.dm0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.MEntryG.dinitG G wr wb9 ml lv sg) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate.deflate_reset (cf_geom_g wr lv wb9 ml sg) wr).
Proof. exact dm0G_init_all. Qed.
