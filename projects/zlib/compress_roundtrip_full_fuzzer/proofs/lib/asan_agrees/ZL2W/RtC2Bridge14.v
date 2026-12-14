(** * ZL2W.RtC2Bridge14 — at compress2's deflate call the zlib 1.4 call is the 1.3.1 call (              ,
                ;           s2, option (b); DEV draft until the TL rules).  NEW.
    - zlib 1.4 changes deflate() on ONE arm ([ZL2.D4d14.TwArm]): Z_FINISH where RT answers Z_OK (a raw stream that
      is complete with nothing pending).  Off that arm RtDeflate14.deflate is RT's ([RtDeflate14.deflate_same]).
    - [dcall14_end]: a call where RT's [D4dLoop.rt_dcall] answers Z_STREAM_END is off that arm (RT does not answer
      Z_OK), so there the 1.4 call [D4d14.rt_dcall14 RtDeflate14.deflate] answers the same.
    - [c2_dcall14_end]: compress2's call at compressBound room is such a call ([RtC2Link.c2_dcall_end]).  So
      RtC2J can rewrite RtC2DeflJ's 1.4 post into the 1.3.1 form RtC2Link / RtC2Tout state.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.ZL2.D4d14 asan_agrees.ZL2.D4d14Twin asan_agrees.ZL2.RtDeflate14 asan_agrees.ZL2.D4dLoop asan_agrees.ZL2.D5Compress2 plain_halts.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtC2Link.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module D4 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14 expanded *)
(* kitfix4 alias stage: Module RD14 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14 expanded *)
(* kitfix4 alias stage: Module D4L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop expanded *)
(* kitfix4 alias stage: Module LK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtC2Link expanded *)
(* kitfix4 alias stage: Module D5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2 expanded *)

(** RT's answer Z_STREAM_END is not the arm (the arm needs RT's Z_OK) *)
Lemma not_arm_end : forall f t t1, deflate f t = DfRet Z_STREAM_END t1 ->
  ~ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.TwArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c f t.
Proof.
  intros f t t1 E (_ & t2 & lf & E2 & _). rewrite E in E2. injection E2 as Ec _.
  unfold Z_STREAM_END, Z_OK in Ec. discriminate.
Qed.

Theorem dcall14_end : forall t din room fl t1 used made,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.rt_dcall t din room fl = (Z_STREAM_END, t1, used, made) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate t din room fl = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.rt_dcall t din room fl.
Proof.
  intros t din room fl t1 used made E.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.rt_dcall in E |- *.
  destruct (deflate fl (RtSession.next_call_rt t din room)) as [c t2|] eqn:ED.
  - injection E as Ec _ _ _. subst c.
    rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_same fl _ (not_arm_end fl _ t2 ED)), ED. reflexivity.
  - injection E as Ec _ _ _. unfold Z_STREAM_ERROR, Z_STREAM_END in Ec. discriminate.
Qed.

(** compress2's one call: deflateInit(level) state, all the input, compressBound room, Z_FINISH *)
Theorem c2_dcall14_end : forall X lv,
  Forall (fun x => 0 <= x < 256) X -> -1 <= lv <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen X <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.RT_INPUT_CAP ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtC2Link.c2_t0 lv) X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.rt_cbound (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen X)) Z_FINISH
  = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.rt_dcall (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtC2Link.c2_t0 lv) X (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D5Compress2.rt_cbound (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.ZL2.RtLoop.rlen X)) Z_FINISH.
Proof.
  intros X lv HB Hl HC.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtC2Link.c2_dcall_end X lv HB Hl HC) as (t1 & used & c & E & _).
  exact (dcall14_end _ _ _ _ _ _ _ E).
Qed.
