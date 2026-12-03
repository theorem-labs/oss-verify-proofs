(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W.ZHistRGM: NEW twin of              (md5                                 ), pc-inflate           , I4a (               ):
   rel2_match_g by mgen_exM, so its Rel2 has MSteps. *)
(** * R2.ZHistRG — layer 2: a MATCH trip with any room (pc-inflate,           ; Z1's S2) *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchFull.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchG2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma gpre_rel : forall a b y u, RelH a b y u -> GPre y -> ir_out (w_r u) < 2 ^ 64 ->
  0 <= is_wnext (w_s u) < 2 ^ 32 -> 0 <= is_whave (w_s u) < 2 ^ 32 -> GPre u.
Proof.
  intros a b y u R (Hm & Ho & Ho2 & HL & Hl & Hc & Hp & Hout & Hwn & Hwh & Hlen) Hou Hwnu Hwhu.
  pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (E1 : is_mode (w_s y) = is_mode (w_s u)) by (rewrite Rs; reflexivity).
  assert (E2 : is_offset (w_s y) = is_offset (w_s u)) by (rewrite Rs; reflexivity).
  assert (E3 : is_length (w_s y) = is_length (w_s u)) by (rewrite Rs; reflexivity).
  unfold GPre. rewrite <- E1, <- E2, <- E3. repeat split; try lia.
Qed.

Lemma rel2_match_g : forall fl a b y u y1, RelH a b y u -> GPre y -> GPre u ->
  dispatch ivar_slow fl y = ARun tt y1 ->
  exists u1, dispatch ivar_slow fl u = ARun tt u1 /\ Rel2 fl a b y1 u1.
Proof.
  intros fl a b y u y1 R Py Pu Ey.
  destruct (mgen_exM ivar_slow fl y Py) as (ys & My & MSy).
  destruct (mgen_exM ivar_slow fl u Pu) as (us & Mu & MSu).
  pose proof Py as Py'. destruct Py' as (Hm & Ho & _ & HL & Hl & _).
  pose proof (relh_mgen ivar_slow fl a b y u ys us R My Mu ltac:(lia) ltac:(lia) ltac:(lia)) as Rs.
  assert (L0 : ir_left (w_r y) <> 0).
  { intros E0. rewrite dispatch_MATCH in Ey by exact Hm. rewrite (arm_MATCH_leave ivar_slow y E0) in Ey.
    discriminate Ey. }
  assert (L0u : ir_left (w_r u) <> 0) by (rewrite <- (rh_left _ _ _ _ R); exact L0).
  destruct My as (Sy & _ & Py2 & _). destruct Mu as (Su & _ & Pu2 & _). cbv zeta in Py2, Pu2.
  assert (El : is_length (w_s u) = is_length (w_s y)) by (rewrite (rh_s _ _ _ _ R); reflexivity).
  inversion MSy as [y0 E0 | y0 y1' ys' Hmy Ed MSy' E0 E1]; subst.
  - exfalso. lia.
  - rewrite Ed in Ey. injection Ey as <-.
    inversion MSu as [u0 E0 | u0 u1 us' Hmu' Edu MSu' E0 E1]; subst.
    + exfalso. rewrite El, <- (rh_left _ _ _ _ R) in Pu2. lia.
    + exists u1. split; [exact Edu|]. exists ys, us. auto.
Qed.

End RtBudS.
