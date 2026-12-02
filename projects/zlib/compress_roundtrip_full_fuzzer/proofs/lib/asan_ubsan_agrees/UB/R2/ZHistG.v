(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistG — layer 2: room-limited whole matches on both runs end related (pc-inflate,           ; Z1's S2) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchFull.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchSrc.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchG.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma relh_mgen : forall iv fl a b y u y' u', RelH a b y u -> mgen iv fl y y' -> mgen iv fl u u' ->
  1 <= is_offset (w_s y) <= ir_put (w_r y) + is_whave (w_s y) -> 0 <= is_length (w_s y) -> 0 <= ir_left (w_r y) ->
  RelH a b y' u'.
Proof.
  intros iv fl a b y u y' u' R (Sy & Fsy & Py & Lfy & By & Uy & Fcy & Fry & Lny)
    (Su & Fsu & Pu & Lfu & Bu & Uu & Fcu & Fru & Lnu) Ho HL Hl.
  pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (El : is_length (w_s y) = is_length (w_s u)) by (rewrite Rs; reflexivity).
  assert (Eo : is_offset (w_s y) = is_offset (w_s u)) by (rewrite Rs; reflexivity).
  rewrite <- El, <- Rlf in Pu, Lfu, Bu, Uu, Fsu.
  set (c := Z.min (is_length (w_s y)) (ir_left (w_r y))) in *.
  assert (Hc : 0 <= c <= ir_left (w_r y)) by (unfold c; lia).
  destruct Fry as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7). destruct Fru as (U1 & U2 & U3 & U4 & U5 & U6 & U7).
  assert (Iy : ic_input (w_c y') = ic_input (w_c y)) by (rewrite Fcy; reflexivity).
  assert (Iu : ic_input (w_c u') = ic_input (w_c u)) by (rewrite Fcu; reflexivity).
  assert (My' : ic_msg (w_c y') = ic_msg (w_c y)) by (rewrite Fcy; reflexivity).
  assert (Mu' : ic_msg (w_c u') = ic_msg (w_c u)) by (rewrite Fcu; reflexivity).
  assert (Ty : ic_total_out (w_c y') = ic_total_out (w_c y)) by (rewrite Fcy; reflexivity).
  assert (Tu : ic_total_out (w_c u') = ic_total_out (w_c u)) by (rewrite Fcu; reflexivity).
  assert (Out : forall j, 0 <= j -> arr_get (ic_outbuf (w_c y')) j = arr_get (ic_outbuf (w_c u')) (j + b)).
  { intros j Hj. destruct (Z.le_gt_cases (ir_put (w_r y)) j) as [J1|J1].
    - destruct (Z.lt_ge_cases j (ir_put (w_r y) + c)) as [J2|J2].
      + replace j with (ir_put (w_r y) + (j - ir_put (w_r y))) at 1 by lia. rewrite By by lia.
        replace (j + b) with (ir_put (w_r u) + (j - ir_put (w_r y))) by lia. rewrite Bu by lia.
        rewrite <- Eo. apply (lzb_rel a b y u (is_offset (w_s y))); [exact R | lia | lia].
      + rewrite Uy by lia. rewrite Uu by lia. apply Rob. lia.
    - rewrite Uy by lia. rewrite Uu by lia. apply Rob. lia. }
  (* the window and check fields do not move *)
  assert (Wy : is_window (w_s y') = is_window (w_s y) /\ is_wsize (w_s y') = is_wsize (w_s y)
               /\ is_whave (w_s y') = is_whave (w_s y) /\ is_wnext (w_s y') = is_wnext (w_s y)
               /\ is_check (w_s y') = is_check (w_s y) /\ is_total (w_s y') = is_total (w_s y)).
  { rewrite Fsy. destruct (is_length (w_s y) <=? ir_left (w_r y)); repeat split. }
  assert (Wu : is_window (w_s u') = is_window (w_s u) /\ is_wsize (w_s u') = is_wsize (w_s u)
               /\ is_whave (w_s u') = is_whave (w_s u) /\ is_wnext (w_s u') = is_wnext (w_s u)
               /\ is_check (w_s u') = is_check (w_s u) /\ is_total (w_s u') = is_total (w_s u)
               /\ is_wrap (w_s u') = is_wrap (w_s u) /\ is_flags (w_s u') = is_flags (w_s u)).
  { rewrite Fsu. destruct (is_length (w_s y) <=? ir_left (w_r y)); repeat split. }
  destruct Wy as (Wy1 & Wy2 & Wy3 & Wy4 & Wy5 & Wy6). destruct Wu as (Wu1 & Wu2 & Wu3 & Wu4 & Wu5 & Wu6 & Wu7 & Wu8).
  constructor.
  - rewrite Fsy, Fsu. destruct (is_length (w_s y) <=? ir_left (w_r y)); rewrite Rs at 1; reflexivity.
  - rewrite Y1, U1. exact Rnx.
  - rewrite Y2, U2. exact Rhv.
  - rewrite Py, Pu. lia.
  - rewrite Lfy, Lfu. lia.
  - rewrite Y3, U3. exact Rhd.
  - rewrite Y4, U4. exact Rbt.
  - rewrite Y5, U5. exact Rin.
  - rewrite Y6, U6. exact Rou.
  - rewrite Y7, U7. exact Rrt.
  - intros i Hi. rewrite Iy, Iu. rewrite Y1, Y2 in Hi. apply Rip. exact Hi.
  - exact Out.
  - rewrite Lny, Lnu. exact Rol.
  - rewrite My', Mu'. exact Rms.
  - rewrite Wy2, Wy3, Wu3. exact Rwh.
  - intros d Hd. rewrite Wy3 in Hd.
    rewrite (winbyte_ext (w_s y) (w_s y') d Wy1 Wy2 Wy4). rewrite Rwi by exact Hd. unfold hbyte.
    rewrite (winbyte_ext (w_s u) (w_s u') (d - b) Wu1 Wu2 Wu4).
    destruct (Z.leb_spec d b); [|reflexivity]. rewrite Uu by lia. reflexivity.
  - rewrite Wy5, Wu5, Wu7. unfold UPDATE_CHECK_bytes. rewrite Wu8.
    rewrite (arr_slice_agree (ic_outbuf (w_c u')) (ic_outbuf (w_c u)) 0 b) by (lia || (intros j Hj; apply Uu; lia)).
    exact Rck.
  - rewrite Wy6, Wu6. exact Rtt.
  - rewrite Ty, Tu. exact Rto.
  - exact Ra.
  - rewrite Pu. lia.
  - rewrite Y1, Y2, Lfy. destruct Rnh as (N1 & N2 & N3). lia.
Qed.

End RtBudS.
