(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of           (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZS2a — runs end, the fuel suffices, an end is unique (pc-inflate,           ; Z1's S2, piece 4)

    - [run_ends]: from        's [pinv], a run of trips ends (a leave or a return) within [PHI] trips, since every
      trip that runs lowers [PHI] ([dispatch_ok]'s [apost]).
    - [loop_end]: [inf_loop]'s fuel is more than [PHI], so the loop answers that end: no pause.
    - [end_unique]: two ends reached from the same state are the same. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvTab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition Ends (iv : ivariant) (fl : Z) (w : iw) : Prop := forall x, dispatch iv fl w <> ARun tt x.

Lemma end_unique : forall iv fl n w a b, StepsN iv fl n w a -> Ends iv fl a -> Steps iv fl w b -> Ends iv fl b -> a = b.
Proof.
  intros iv fl n w a b SN Ea Sb Eb. destruct (before_end iv fl w b Sb n a SN Ea) as (m & _ & SNm).
  inversion SNm as [w' H1 H2 | m' w' u v Ed _ H1 H2 H3]; subst; [reflexivity|].
  exfalso. exact (Eb u Ed).
Qed.

Lemma iterK_steps : forall iv fl n w ym k, StepsN iv fl n w ym -> (n <= k)%nat ->
  iterK_nat k (loop_body iv fl) w = iterK_nat (k - n) (loop_body iv fl) ym.
Proof.
  intros iv fl n w ym k H. revert k. induction H as [w | n w u v Ed _ IH]; intros k Hk.
  - rewrite Nat.sub_0_r; reflexivity.
  - destruct k as [|k]; [lia|]. cbn [iterK_nat]. unfold loop_body at 1. rewrite Ed.
    now rewrite (IH k ltac:(lia)).
Qed.

Theorem loop_end : forall iv fl n w ym, StepsN iv fl n w ym -> (n < Z.to_nat (gfuel w))%nat ->
  (forall yf, dispatch iv fl ym = ALeave yf -> inf_loop iv fl w = (SLeave, yf))
  /\ (forall rc yf, dispatch iv fl ym = ARet rc yf -> inf_loop iv fl w = (SRet rc, yf)).
Proof.
  intros iv fl n w ym SN Hn.
  assert (E : inf_loop iv fl w = match iterK_nat (Z.to_nat (gfuel w)) (loop_body iv fl) w with
                                 | inl a' => (SLeave, a') | inr b => b end).
  { unfold inf_loop. rewrite iterZ_nat. reflexivity. }
  rewrite (iterK_steps iv fl n w ym (Z.to_nat (gfuel w)) SN ltac:(lia)) in E.
  destruct (Z.to_nat (gfuel w) - n)%nat as [|k] eqn:K; [lia|].
  cbn [iterK_nat] in E. unfold loop_body at 1 in E.
  split.
  - intros yf Ed. rewrite Ed in E. exact E.
  - intros rc yf Ed. rewrite Ed in E. exact E.
Qed.

Section Ends.
  Variables (iv : ivariant) (fl : Z) (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < rt_bud.
  Hypothesis NO32 : 0 <= NO < 2 ^ 64.

  (** A run from a [pinv] state ends within [PHI] trips, through [pinv] states. *)
  Theorem run_ends : forall w, pinv NI NO WN TOT0 w ->
    exists n ym, StepsN iv fl n w ym /\ Ends iv fl ym /\ (Z.of_nat n <= PHI w)
      /\ (forall v, Steps iv fl w v -> pinv NI NO WN TOT0 v).
  Proof.
    intros w PI. remember (Z.to_nat (PHI w)) as k eqn:Hk. revert w PI Hk.
    induction k as [k IH] using lt_wf_ind. intros w PI Hk.
    pose proof (PHI_nonneg NI NO WN TOT0 w PI) as P0.
    destruct (dispatch_ok iv fl NI NO WN TOT0 NI32 NO32 w PI) as (_ & A).
    destruct (dispatch iv fl w) as [[] w1 | w1 | rc w1] eqn:Ed.
    - cbn [apost] in A. destruct A as (PI1 & LT).
      pose proof (PHI_nonneg NI NO WN TOT0 w1 PI1) as P1.
      destruct (IH (Z.to_nat (PHI w1)) ltac:(lia) w1 PI1 eq_refl) as (n & ym & SN & En & Hn & Hall).
      exists (S n), ym. split; [exact (SNS iv fl n w w1 ym Ed SN)|]. split; [exact En|]. split; [lia|].
      intros v Sv. inversion Sv as [w' H1 H2 | w' u v' Ed' Sv' H1 H2]; subst; [exact PI|].
      rewrite Ed in Ed'. injection Ed' as <-. exact (Hall v Sv').
    - exists 0%nat, w. split; [apply SN0|]. split; [intros x; rewrite Ed; discriminate|]. split; [cbn; lia|].
      intros v Sv. inversion Sv as [w' H1 H2 | w' u v' Ed' Sv' H1 H2]; subst; [exact PI|].
      rewrite Ed in Ed'. discriminate Ed'.
    - exists 0%nat, w. split; [apply SN0|]. split; [intros x; rewrite Ed; discriminate|]. split; [cbn; lia|].
      intros v Sv. inversion Sv as [w' H1 H2 | w' u v' Ed' Sv' H1 H2]; subst; [exact PI|].
      rewrite Ed in Ed'. discriminate Ed'.
  Qed.

  (** So the loop of a [pinv] state answers its run's end. *)
  Theorem loop_answers : forall w, pinv NI NO WN TOT0 w ->
    exists n ym, StepsN iv fl n w ym /\ (forall v, Steps iv fl w v -> pinv NI NO WN TOT0 v)
      /\ ((exists yf, dispatch iv fl ym = ALeave yf /\ inf_loop iv fl w = (SLeave, yf))
          \/ (exists rc yf, dispatch iv fl ym = ARet rc yf /\ inf_loop iv fl w = (SRet rc, yf))).
  Proof.
    intros w PI. destruct (run_ends w PI) as (n & ym & SN & En & Hn & Hall).
    pose proof (PHI_fuel NI NO WN TOT0 w PI) as F.
    assert (Hk : (n < Z.to_nat (gfuel w))%nat) by (unfold gfuel; lia).
    destruct (loop_end iv fl n w ym SN Hk) as (L1 & L2).
    exists n, ym. split; [exact SN|]. split; [exact Hall|].
    destruct (dispatch iv fl ym) as [[] y1 | yf | rc yf] eqn:Ed.
    - exfalso. exact (En y1 Ed).
    - left. exists yf. split; [reflexivity | exact (L1 yf eq_refl)].
    - right. exists rc, yf. split; [reflexivity | exact (L2 rc yf eq_refl)].
  Qed.
End Ends.

End RtBudS.
