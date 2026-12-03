(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of             (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZTrack — layer 2 over a whole run (pc-inflate,           ; Z1's S2, piece 2)

    Layer 2 relates one trip of the window run [y] to one trip of the buffer run [u] ([dispatch_relH] /
    [dispatch_relHC]), up to a stutter at MATCH ([Rel2]). Here the trips are chained: when [y]'s run ends (a leave or
    a return after some trips), [u]'s run ends the same way, and the end states are related ([RX]).
    The per-mode facts are hypotheses on every related pair reachable from the start pair ([HQ] / [HQC]); piece 1
    (the bridge from        's pinv) discharges them. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZMatchM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistRM.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Import ListNotations.
Local Open Scope Z_scope.

(** Trips, counted. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Inductive StepsN (iv : ivariant) (fl : Z) : nat -> iw -> iw -> Prop :=
| SN0 : forall w, StepsN iv fl 0 w w
| SNS : forall n w u v, dispatch iv fl w = ARun tt u -> StepsN iv fl n u v -> StepsN iv fl (S n) w v.

Lemma StepsN_Steps : forall iv fl n w v, StepsN iv fl n w v -> Steps iv fl w v.
Proof.
  intros iv fl n w v H. induction H as [w | n w u v Ed _ IH]; [apply St_refl | exact (St_step iv fl w u v Ed IH)].
Qed.

Lemma Steps_StepsN : forall iv fl w v, Steps iv fl w v -> exists n, StepsN iv fl n w v.
Proof.
  intros iv fl w v H. induction H as [w | w u v Ed _ (n & IH)]; [exists 0%nat; apply SN0 |].
  exists (S n). exact (SNS iv fl n w u v Ed IH).
Qed.

(** A state reached by trips lies on the way to the run's end, fewer trips from it. *)
Lemma before_end : forall iv fl w a, Steps iv fl w a -> forall n ym, StepsN iv fl n w ym ->
  (forall x, dispatch iv fl ym <> ARun tt x) -> exists m, (m <= n)%nat /\ StepsN iv fl m a ym.
Proof.
  intros iv fl w a H. induction H as [w | w w1 a Ed _ IH]; intros n ym SN NR.
  - exists n. split; [lia | exact SN].
  - inversion SN as [w' Hw1 Hw2 | n' w' w1' v Ed' SN' Hn Hw Hv]; subst.
    + exfalso. exact (NR w1 Ed).
    + rewrite Ed in Ed'. injection Ed' as <-.
      destruct (IH n' ym SN' NR) as (m & Hm & SNm). exists m. split; [lia | exact SNm].
Qed.

Section Track.
  Variables (D fl a b : Z) (y0 u0 : iw).
  Hypothesis HQ : forall y u, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RelH a b y u -> QH D a b y u.
  Hypothesis HQC : forall y u, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RelHC a b y u -> QHC y.
  Hypothesis HF : FutOK D fl u0.

  Lemma dout_at : forall y u, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RX a b y u ->
    DOut fl a b (dispatch ivar_slow fl) y u.
  Proof.
    intros y u Hy Hu [R | R].
    - apply (dispatch_relH D); [exact R | exact (HQ y u Hy Hu R) | exact (proj2 (HF u Hu))].
    - apply dispatch_relHC; [exact R | exact (HQC y u Hy Hu R)].
  Qed.

  (** The run of [y] ends in [r] after [n] trips: the run of [u] ends the same way, related. *)
  Theorem track_end : forall n y u ym, Steps ivar_slow fl y0 y -> Steps ivar_slow fl u0 u -> RX a b y u ->
    StepsN ivar_slow fl n y ym ->
    (forall yf, dispatch ivar_slow fl ym = ALeave yf ->
       exists um uf, Steps ivar_slow fl u um /\ dispatch ivar_slow fl um = ALeave uf /\ RX a b yf uf)
    /\ (forall rc yf, dispatch ivar_slow fl ym = ARet rc yf ->
       exists um uf, Steps ivar_slow fl u um /\ dispatch ivar_slow fl um = ARet rc uf /\ RX a b yf uf).
  Proof.
    induction n as [n IH] using lt_wf_ind. intros y u ym Hy Hu R SN.
    destruct (dout_at y u Hy Hu R) as (D1 & D2 & D3).
    inversion SN as [w Hw1 Hw2 | n' w y1 v Ed SN' Hn Hw Hv]; subst.
    - split.
      + intros yf E. destruct (D3 yf E) as (uf & Eu & R'). exists u, uf. split; [apply St_refl | split; assumption].
      + intros rc yf E. destruct (D2 rc yf E) as (uf & Eu & R'). exists u, uf.
        split; [apply St_refl | split; assumption].
    - destruct (D1 y1 Ed) as (u1 & Eu1 & [(ys & us & MSy & MSu & Rs) | Rc]).
      all: try (pose proof (MSteps_Steps _ _ _ _ MSy) as Sy; pose proof (MSteps_Steps _ _ _ _ MSu) as Su).
      + (* a stutter: both runs reach related states [ys] / [us] *)
        assert (Hys : Steps ivar_slow fl y0 ys) by exact (Steps_trans _ _ _ _ _ Hy (St_step _ _ _ _ _ Ed Sy)).
        assert (Hus : Steps ivar_slow fl u0 us) by exact (Steps_trans _ _ _ _ _ Hu (St_step _ _ _ _ _ Eu1 Su)).
        split.
        * intros yf E.
          destruct (before_end _ _ _ _ Sy n' ym SN' ltac:(intros x; rewrite E; discriminate)) as (m & Hm & SNm).
          destruct (IH m ltac:(lia) ys us ym Hys Hus (or_introl Rs) SNm) as (IHl & _).
          destruct (IHl yf E) as (um & uf & Sum & Eum & R').
          exists um, uf. split; [exact (St_step _ _ _ _ _ Eu1 (Steps_trans _ _ _ _ _ Su Sum)) | split; assumption].
        * intros rc yf E.
          destruct (before_end _ _ _ _ Sy n' ym SN' ltac:(intros x; rewrite E; discriminate)) as (m & Hm & SNm).
          destruct (IH m ltac:(lia) ys us ym Hys Hus (or_introl Rs) SNm) as (_ & IHr).
          destruct (IHr rc yf E) as (um & uf & Sum & Eum & R').
          exists um, uf. split; [exact (St_step _ _ _ _ _ Eu1 (Steps_trans _ _ _ _ _ Su Sum)) | split; assumption].
      + (* after CHECK's accounting *)
        assert (Hy1 : Steps ivar_slow fl y0 y1) by exact (Steps_trans _ _ _ _ _ Hy (Steps_one _ _ _ _ Ed)).
        assert (Hu1 : Steps ivar_slow fl u0 u1) by exact (Steps_trans _ _ _ _ _ Hu (Steps_one _ _ _ _ Eu1)).
        destruct (IH n' ltac:(lia) y1 u1 ym Hy1 Hu1 (or_intror Rc) SN') as (IHl & IHr).
        split.
        * intros yf E. destruct (IHl yf E) as (um & uf & Sum & Eum & R').
          exists um, uf. split; [exact (St_step _ _ _ _ _ Eu1 Sum) | split; assumption].
        * intros rc yf E. destruct (IHr rc yf E) as (um & uf & Sum & Eum & R').
          exists um, uf. split; [exact (St_step _ _ _ _ _ Eu1 Sum) | split; assumption].
  Qed.
End Track.

End RtBudS.
