(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W.ZHistRM: NEW twin of             (md5                                 ), pc-inflate           , I4a (               ):
   Rel2's steps are MSteps, trips taken at MATCH only (R2W.ZMatchM). *)
(** * R2.ZHistR — layer 2 with stuttering at MATCH (pc-inflate,           ; Z1's S2)

    [Rel2 fl a b y u]: both runs reach, by trips, states related by [RelH].  A trip that ends inside a match is
    related through the end of the whole match ([mfull_ex] on both sides, [relh_mfull]). *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchFull.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMatchRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition Rel2 (fl a b : Z) (y u : iw) : Prop :=
  exists ys us, MSteps ivar_slow fl y ys /\ MSteps ivar_slow fl u us /\ RelH a b ys us.

Lemma Rel2_of : forall fl a b y u, RelH a b y u -> Rel2 fl a b y u.
Proof. intros fl a b y u R. exists y, u. split; [apply MS_refl | split; [apply MS_refl | exact R]]. Qed.

(** [MPre] moves from the smaller-history run to the other. *)
Lemma mpre_rel : forall a b y u, RelH a b y u -> MPre y -> ir_out (w_r u) < 2 ^ 64 ->
  0 <= is_wnext (w_s u) < 2 ^ 32 -> 0 <= is_whave (w_s u) < 2 ^ 32 -> MPre u.
Proof.
  intros a b y u R (Hm & Ho & Ho2 & HL & HL2 & Hc & Hp & Hout & Hwn & Hwh & Hlen) Hou Hwnu Hwhu.
  pose proof R as R'.
  destruct R' as [Rs Rnx Rhv Rpt Rlf Rhd Rbt Rin Rou Rrt Rip Rob Rol Rms Rwh Rwi Rck Rtt Rto Ra Rb Rnh].
  assert (E1 : is_mode (w_s y) = is_mode (w_s u)) by (rewrite Rs; reflexivity).
  assert (E2 : is_offset (w_s y) = is_offset (w_s u)) by (rewrite Rs; reflexivity).
  assert (E3 : is_length (w_s y) = is_length (w_s u)) by (rewrite Rs; reflexivity).
  unfold MPre. rewrite <- E1, <- E2, <- E3. repeat split; try lia.
Qed.

(** A trip at mode MATCH, from related states that both meet [MPre]. *)
Lemma rel2_match : forall fl a b y u y1, RelH a b y u -> MPre y -> MPre u ->
  dispatch ivar_slow fl y = ARun tt y1 ->
  exists u1, dispatch ivar_slow fl u = ARun tt u1 /\ Rel2 fl a b y1 u1.
Proof.
  intros fl a b y u y1 R Py Pu Ey.
  destruct (mfull_exM ivar_slow fl y Py) as (ys & My & MSy).
  destruct (mfull_exM ivar_slow fl u Pu) as (us & Mu & MSu).
  pose proof (relh_mfull ivar_slow fl a b y u ys us R My Mu) as Rs.
  destruct Py as (Hm & Ho & _ & HL & _). destruct Pu as (Hmu & _).
  specialize (Rs ltac:(lia) ltac:(lia)).
  destruct My as (Sy & My' & _). destruct Mu as (Su & Mu' & _).
  inversion MSy as [y0 E0 | y0 y1' ys' Hmy Ed MSy' E0 E1]; subst.
  - rewrite Hm in My'. discriminate My'.
  - rewrite Ed in Ey. injection Ey as <-.
    inversion MSu as [u0 E0 | u0 u1 us' Hmu' Edu MSu' E0 E1]; subst.
    + rewrite Hmu in Mu'. discriminate Mu'.
    + exists u1. split; [exact Edu|]. exists ys, us. auto.
Qed.

(** The Steps form of [Rel2], for the users that only need it. *)
Lemma Rel2_steps : forall fl a b y u, Rel2 fl a b y u ->
  exists ys us, Steps ivar_slow fl y ys /\ Steps ivar_slow fl u us /\ RelH a b ys us.
Proof.
  intros fl a b y u (ys & us & Sy & Su & R). exists ys, us.
  split; [exact (MSteps_Steps _ _ _ _ Sy) | split; [exact (MSteps_Steps _ _ _ _ Su) | exact R]].
Qed.

End RtBudS.
