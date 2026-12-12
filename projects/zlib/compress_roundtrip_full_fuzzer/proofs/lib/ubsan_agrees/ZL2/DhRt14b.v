(** * ZL2.DhRt14b —        DH at zlib 1.4's model: DhRt14's step with DH_INIT, DH_CNT, DH_END and DH5.

    OWNER: mmap-port (          ; DH's 1.4 instance). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [dh14_rt_l0 : L0Start -> DH zo14RT]: DH_STEP is DhRt14's; the rest reads only deflateInit2, deflateEnd, the
    counters and compress2, which 1.4's record shares with 1.3.1's (DhRt, DhStart, D5Close). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D5Compress2 ubsan_agrees.ZL2.D5Close ubsan_agrees.ZL2.DhCls ubsan_agrees.ZL2.DhRt
  ubsan_agrees.ZL2.DhStart ubsan_agrees.ZL2.DhRt14.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

Local Notation zo := (zo14RT IS ii ic ie iti ito cu).

Theorem dh14_init : DhStart -> DH_INIT zo dh_reach_rt.
Proof. intros HS st Hst. exact (HS st Hst). Qed.

Theorem dh14_cnt : DH_CNT zo dh_reach_rt.
Proof.
  intros st s fed out Hr. cbn [d_tin d_tout zo14RT]. unfold rt_dtin, rt_dtout.
  assert (C : forall Aux Init Open, Reach Aux Init Open s fed out ->
            zs_totalin (d_strm s) mod 2 ^ 64 = rlen fed mod 2 ^ 64
            /\ zs_totalout (d_strm s) mod 2 ^ 64 = rlen out mod 2 ^ 64)
    by (intros Aux Init Open (_ & _ & _ & _ & To & Ti); rewrite To, Ti; split; reflexivity).
  unfold dh_reach_rt in Hr. cbv zeta in Hr.
  destruct (zdefl_level (s_level st) =? 0); [exact (C _ _ _ Hr)|].
  destruct (s_strategy st =? Z_HUFFMAN_ONLY); [exact (C _ _ _ Hr)|].
  destruct (s_strategy st =? Z_RLE); exact (C _ _ _ Hr).
Qed.

Theorem dh14_end : DH_END zo.
Proof.
  intros st s0 s _ _ _. cbn [d_end zo14RT]. unfold rt_dend.
  destruct (d_status s =? BUSY_STATE); [right | left]; reflexivity.
Qed.

Theorem dh14_5 : DH5 zo.
Proof. exact (dh5_holds zo (fun _ _ _ => eq_refl) (fun _ => eq_refl)). Qed.

Theorem dh14_rt_l0 : L0Start -> DH zo.
Proof.
  intros HL.
  split; [exists dh_reach_rt; split; [exact (dh14_init (dh_start_of HL))|]; split; [exact (dh_step14_rt IS ii ic ie iti ito cu) | exact dh14_cnt]|].
  split; [exact dh14_end | exact dh14_5].
Qed.

End Zo.
