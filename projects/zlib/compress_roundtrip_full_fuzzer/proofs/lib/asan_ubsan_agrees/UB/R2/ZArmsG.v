(* U twin of             (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZArmsG — the block arms on the slow machine (pc-inflate,           ; Z1's S2)

    Under [match_rng] at the trip's start:
    - COPY / COPY_ / STORED: the stored block (COPY is the chunk-relaxed arm of ZArmsB2);
    - TYPE / TYPEDO, LENGTH / DONE, BAD, MEM, LIT: [MonoA];
    - TABLE -> LENLENS -> CODELENS -> LEN_ -> LEN: the dynamic block header runs into the first symbol within one
      trip; its loops are [MonoA] and keep the ranges by induction. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsB2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** The stored block *)

Lemma MonoCP_COPY : forall iv fl,
  MonoCP (fun V => is_mode (w_s V) = COPY /\ match_rng V) (dispatch iv fl) arm_COPY.
Proof.
  intros iv fl dI dO V u M [Hm Hr]. destruct Hr as (_ & _ & _ & Hl & _).
  destruct (MonoC_COPY iv fl dI dO V u Hm M Hl) as (R1 & R2 & R3).
  split; [exact R1 | split].
  - intros rc V1 E. exfalso. exact (R2 rc V1 E).
  - intros V1 E. right. exact (R3 V1 E).
Qed.

Lemma MonoCP_COPY_ : forall iv fl, MonoCP match_rng (dispatch iv fl) arm_COPY_.
Proof.
  intros iv fl. unfold arm_COPY_.
  eapply MonoCP_bind with (Q := fun _ V1 => is_mode (w_s V1) = COPY /\ match_rng V1).
  - apply MonoA_set_mode.
  - intros V a V1 R E. unfold set_mode, us in E. injection E as _ <-. split; [reflexivity|].
    apply match_rng_srng in R. apply match_rng_srng. exact R.
  - intros _. apply MonoCP_COPY.
Qed.

Lemma MonoCP_STORED : forall iv fl, MonoCP match_rng (dispatch iv fl) (arm_STORED iv fl).
Proof. intros iv fl. unfold arm_STORED. mcp. apply MonoCP_COPY_. Qed.

(** ** Arms that compose from the primitives *)

Lemma MonoA_TYPEDO : forall iv fl, MonoA (arm_TYPEDO iv fl).
Proof. intros iv fl. unfold arm_TYPEDO. monoa. Qed.

Lemma MonoA_TYPE : forall iv fl, MonoA (arm_TYPE iv fl).
Proof. intros iv fl. unfold arm_TYPE. apply MonoA_if; [apply MonoA_leave | apply MonoA_TYPEDO]. Qed.

Lemma MonoA_DONE : MonoA arm_DONE.
Proof. unfold arm_DONE. monoa. Qed.

Lemma MonoA_LENGTH : MonoA arm_LENGTH.
Proof. unfold arm_LENGTH. monoa. apply MonoA_DONE. Qed.

Lemma MonoA_BAD : MonoA arm_BAD.
Proof. unfold arm_BAD. monoa. Qed.

Lemma MonoA_MEM : MonoA arm_MEM.
Proof. unfold arm_MEM. monoa. Qed.

(** ** The dynamic block header *)

Lemma MonoA_lenlens_while1 : forall k, MonoA (lenlens_while1 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while1]; [apply MonoA_ret|]. unfold set_lens. monoa. apply IH.
Qed.

Lemma Keeps_lenlens_while1 : forall k, Keeps (lenlens_while1 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while1]; [apply Keeps_ret|]. unfold set_lens. keeps. apply IH.
Qed.

Lemma MonoA_lenlens_while2 : forall k, MonoA (lenlens_while2 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while2]; [apply MonoA_ret|]. unfold set_lens. monoa. apply IH.
Qed.

Lemma Keeps_lenlens_while2 : forall k, Keeps (lenlens_while2 k).
Proof.
  induction k as [|k IH]; cbn [lenlens_while2]; [apply Keeps_ret|]. unfold set_lens. keeps. apply IH.
Qed.

Lemma MonoA_codelens_body : MonoA codelens_body.
Proof. unfold codelens_body, set_lens, lens_repeat. monoa. Qed.

Lemma Keeps_codelens_body : Keeps codelens_body.
Proof. unfold codelens_body, set_lens, lens_repeat. keeps. Qed.

Lemma MonoA_codelens_while : forall k, MonoA (codelens_while k).
Proof.
  induction k as [|k IH]; cbn [codelens_while]; [apply MonoA_ret|].
  monoa; first [apply MonoA_codelens_body | apply IH].
Qed.

Lemma Keeps_codelens_while : forall k, Keeps (codelens_while k).
Proof.
  induction k as [|k IH]; cbn [codelens_while]; [apply Keeps_ret|].
  keeps; first [apply Keeps_codelens_body | apply IH].
Qed.

Lemma MonoCP_LEN_s : forall fl, MonoCP match_rng (dispatch ivar_slow fl) (arm_LEN_ ivar_slow).
Proof.
  intros fl. unfold arm_LEN_. apply MonoCP_bindK; [apply MonoA_set_mode | keeps | intros _]. apply MonoCP_LENs.
Qed.

Lemma MonoCP_CODELENS : forall fl, MonoCP match_rng (dispatch ivar_slow fl) (arm_CODELENS ivar_slow fl).
Proof.
  intros fl. unfold arm_CODELENS.
  apply MonoCP_bindK; [apply MonoA_codelens_while | apply Keeps_codelens_while | intros _].
  mcp. apply MonoCP_LEN_s.
Qed.

Lemma MonoCP_LENLENS : forall fl, MonoCP match_rng (dispatch ivar_slow fl) (arm_LENLENS ivar_slow fl).
Proof.
  intros fl. unfold arm_LENLENS.
  apply MonoCP_bindK; [apply MonoA_lenlens_while1 | apply Keeps_lenlens_while1 | intros _].
  apply MonoCP_bindK; [apply MonoA_lenlens_while2 | apply Keeps_lenlens_while2 | intros _].
  mcp. apply MonoCP_CODELENS.
Qed.

Lemma MonoCP_TABLE : forall fl, MonoCP match_rng (dispatch ivar_slow fl) (arm_TABLE ivar_slow fl).
Proof. intros fl. unfold arm_TABLE. mcp. apply MonoCP_LENLENS. Qed.
