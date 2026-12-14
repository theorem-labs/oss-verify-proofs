(** * ZL2W.RtC2Link — the model side of compress2 at J (              ,           ).  NEW.
    - [c2_arm]: at level -1 .. 9 RtMSpecA's compress2 arm is RtDinitJd's [c2_dallocA 15 8], its continuation
      deflateEnd's frees then [rt_compress2];
    - [c2_t0]: the model's deflate state after deflateInit(level) at 15 / 8 / strategy 0 (D3Geom.d3_init2);
    - [c2_rt_compress2_dcall]: [rt_compress2] is D4dLoop's [rt_dcall] at [c2_t0] (all the input, all the room,
      Z_FINISH), its code mapped by compress.c's [err == Z_STREAM_END ? Z_OK : err] and its one-more-call Z_BUF_ERROR;
    - [c2_dcall_end]: at compressBound room (D5Close.dh5_rt_holds) that call returns Z_STREAM_END. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZRepro.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Close.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtSession.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.DMatchDefsG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitJd.
Import ListNotations.
Open Scope Z_scope.

(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RMP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMProg expanded *)
(* kitfix4 alias stage: Module D3G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D3Geom expanded *)
(* kitfix4 alias stage: Module D4L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop expanded *)
(* kitfix4 alias stage: Module D5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2 expanded *)
Module PB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Base.
(* kitfix4 alias stage: Module PD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate expanded *)
(* kitfix4 alias stage: Module RCk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk expanded *)
(* kitfix4 alias stage: Module DMG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.DMatchDefsG expanded *)
(* kitfix4 alias stage: Module ZR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZRepro expanded *)
(* kitfix4 alias stage: Module DJd := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitJd expanded *)

(** compress.c's return code after the loop: the first call's code, Z_OK (room ran out) becoming the second call's
    Z_BUF_ERROR *)
Definition c2_code (c : Z) : Z :=
  if Z.eqb c PB.Z_STREAM_END then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_OK
  else if Z.eqb c PB.Z_OK then OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_BUF_ERROR else c.

(** the model state after deflateInit(level) at windowBits 15, memLevel 8, the default strategy *)
Definition c2_t0 (lv : Z) : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.deflate_reset (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Bridge.DMatch.DMatchDefsG.cf_geom_g (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wrap 15) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.zdefl_level lv) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_w 15) 8 0) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wrap 15).

Lemma c2_defl_new : forall lv, -1 <= lv <= 9 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.defl_new lv 8 15 8 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZRepro.ZR_STRATEGY = Some (c2_t0 lv).
Proof.
  intros lv Hl. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.defl_new, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZRepro.ZR_STRATEGY.
  rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_init2 lv 15 8 0 Hl ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.D3Geom.d3_wb_ok; lia) ltac:(lia) ltac:(lia)). reflexivity.
Qed.

Lemma c2_t0_out : forall lv, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.zs_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_strm (c2_t0 lv)) = [].
Proof. intros lv. reflexivity. Qed.

Lemma c2_rt_compress2_dcall : forall X b lv, -1 <= lv <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.rt_compress2 X b lv = let '(c, _, _, outb) := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.rt_dcall (c2_t0 lv) X b PB.Z_FINISH in (c2_code c, outb).
Proof.
  intros X b lv Hl. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.rt_compress2. rewrite (c2_defl_new lv Hl). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.rt_dcall.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.RtSession.next_call_rt.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.deflate PB.Z_FINISH _) as [code s2|]; [| reflexivity].
  rewrite c2_t0_out. cbn [length skipn]. unfold c2_code.
  destruct (code =? PB.Z_STREAM_END); [reflexivity|]. destruct (code =? PB.Z_OK); reflexivity.
Qed.

(** at compressBound room the first Z_FINISH call ends the stream (D5Close.dh5_rt_holds) *)
Lemma c2_dcall_end : forall X lv,
  Forall (fun x => 0 <= x < 256) X -> -1 <= lv <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen X <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RT_INPUT_CAP ->
  exists t1 used c,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.rt_dcall (c2_t0 lv) X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.rt_cbound (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen X)) PB.Z_FINISH
      = (PB.Z_STREAM_END, t1, used, c)
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.rt_compress2 X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.rt_cbound (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen X)) lv
       = (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_OK, c).
Proof.
  intros X lv HB Hl HC.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Close.dh5_rt_holds X lv HB Hl HC) as (c & EC & _).
  pose proof EC as EC'. rewrite (c2_rt_compress2_dcall X _ lv Hl) in EC'.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.rt_dcall (c2_t0 lv) X _ PB.Z_FINISH) as [[[code t1] used] outb] eqn:ED.
  injection EC' as EK EO. subst outb.
  unfold c2_code in EK.
  destruct (Z.eqb_spec code PB.Z_STREAM_END) as [E1|N1].
  - subst code. exists t1, used, c. split; [reflexivity| exact EC].
  - destruct (Z.eqb_spec code PB.Z_OK) as [E0|N0].
    + exfalso. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_BUF_ERROR,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_OK in EK. lia.
    + exfalso. apply N0. rewrite EK. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RZ_OK, PB.Z_OK. reflexivity.
Qed.

Section Arm.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

(** the arm at an accepted level is c2_dallocA at 15 / 8 *)
Lemma c2_arm : forall src cl lv, -1 <= lv <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zc_compress2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA cu u2win) src cl lv
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDinitJd.c2_dallocA 15 8 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret (-4, []))
      (fun b => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.dfree_sA b) (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.rt_compress2 src cl lv)))
      (fun b1 b2 b3 b4 p0 =>
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.try_free_sA b4) (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.try_free_sA b3) (fun _ =>
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.try_free_sA b2) (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.try_free_sA b1) (fun _ =>
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA p0) (fun _ => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret (-4, []))))))).
Proof.
  intros src cl lv Hl. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.rzc_specA. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtMProg.zc_compress2].
  replace (negb (lv =? -1) && ((lv <? 0) || (9 <? lv)))%bool with false.
  - reflexivity.
  - destruct (Z.eqb_spec lv (-1)); [reflexivity|].
    destruct (Z.ltb_spec lv 0); [lia|]. destruct (Z.ltb_spec 9 lv); [lia|]. reflexivity.
Qed.
End Arm.
