(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZHistN — layer 2: whole matches on both runs end related (pc-inflate,           ; Z1's S2) *)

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
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma relh_mfull : forall iv fl a b y u y' u', RelH a b y u -> mfull iv fl y y' -> mfull iv fl u u' ->
  1 <= is_offset (w_s y) <= ir_put (w_r y) + is_whave (w_s y) -> 0 <= is_length (w_s y) <= ir_left (w_r y) ->
  RelH a b y' u'.
Proof.
  intros iv fl a b y u y' u' R (Sy & My & Ly & Py & Lfy & By & Uy & Fsy & Fcy & Fry & Lny)
    (Su & Mu & Lu & Pu & Lfu & Bu & Uu & Fsu & Fcu & Fru & Lnu) Ho HL.
  pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (El : is_length (w_s y) = is_length (w_s u)) by (rewrite Rs; reflexivity).
  assert (Eo : is_offset (w_s y) = is_offset (w_s u)) by (rewrite Rs; reflexivity).
  destruct Fry as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7). destruct Fru as (U1 & U2 & U3 & U4 & U5 & U6 & U7).
  assert (Iy : ic_input (w_c y') = ic_input (w_c y)) by (rewrite Fcy; reflexivity).
  assert (Iu : ic_input (w_c u') = ic_input (w_c u)) by (rewrite Fcu; reflexivity).
  assert (My' : ic_msg (w_c y') = ic_msg (w_c y)) by (rewrite Fcy; reflexivity).
  assert (Mu' : ic_msg (w_c u') = ic_msg (w_c u)) by (rewrite Fcu; reflexivity).
  assert (Ty : ic_total_out (w_c y') = ic_total_out (w_c y)) by (rewrite Fcy; reflexivity).
  assert (Tu : ic_total_out (w_c u') = ic_total_out (w_c u)) by (rewrite Fcu; reflexivity).
  (* the output arrays *)
  assert (Out : forall j, 0 <= j -> arr_get (ic_outbuf (w_c y')) j = arr_get (ic_outbuf (w_c u')) (j + b)).
  { intros j Hj. destruct (Z.le_gt_cases (ir_put (w_r y)) j) as [J1|J1].
    - destruct (Z.lt_ge_cases j (ir_put (w_r y) + is_length (w_s y))) as [J2|J2].
      + replace j with (ir_put (w_r y) + (j - ir_put (w_r y))) at 1 by lia. rewrite By by lia.
        replace (j + b) with (ir_put (w_r u) + (j - ir_put (w_r y))) by lia. rewrite Bu by lia.
        rewrite <- Eo. apply (lzb_rel a b y u (is_offset (w_s y))); [exact R | lia | lia].
      + rewrite Uy by lia. rewrite Uu by lia. apply Rob. lia.
    - rewrite Uy by lia. rewrite Uu by lia. apply Rob. lia. }
  constructor.
  - rewrite Fsy, Fsu. rewrite Rs at 1. reflexivity.
  - rewrite Y1, U1. exact Rnx.
  - rewrite Y2, U2. exact Rhv.
  - rewrite Py, Pu, El. lia.
  - rewrite Lfy, Lfu, El. lia.
  - rewrite Y3, U3. exact Rhd.
  - rewrite Y4, U4. exact Rbt.
  - rewrite Y5, U5. exact Rin.
  - rewrite Y6, U6. exact Rou.
  - rewrite Y7, U7. exact Rrt.
  - intros i Hi. rewrite Iy, Iu. rewrite Y1, Y2 in Hi. apply Rip. exact Hi.
  - exact Out.
  - rewrite Lny, Lnu. exact Rol.
  - rewrite My', Mu'. exact Rms.
  - rewrite Fsy, Fsu. exact Rwh.
  - intros d Hd. rewrite Fsy in Hd |- *. change (winbyte (iset_mode (iset_length (w_s y) 0) LEN) d) with (winbyte (w_s y) d).
    rewrite Rwi by exact Hd. unfold hbyte. rewrite Fsu.
    destruct (Z.leb_spec d b); [|reflexivity]. rewrite Uu by lia. reflexivity.
  - rewrite Fsy, Fsu. change (is_check (iset_mode (iset_length (w_s y) 0) LEN)) with (is_check (w_s y)).
    rewrite Rck. rewrite (arr_slice_agree (ic_outbuf (w_c u')) (ic_outbuf (w_c u)) 0 b) by (lia || (intros j Hj; apply Uu; lia)).
    reflexivity.
  - rewrite Fsy, Fsu. exact Rtt.
  - rewrite Ty, Tu. exact Rto.
  - exact Ra.
  - rewrite Pu. rewrite <- El. lia.
  - rewrite Y1, Y2, Lfy. destruct Rnh as (N1 & N2 & N3). lia.
Qed.

End RtBudS.
