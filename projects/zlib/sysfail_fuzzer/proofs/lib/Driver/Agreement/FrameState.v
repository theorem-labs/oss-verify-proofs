(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysWfKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokTickSA.
Local Open Scope Z_scope.
#[local] Abbreviation ds := (dstate aptr zt zobj).
Definition stable (F : ds -> Prop) := forall d d', F d -> MokPrimSA.vmeq d d' ->
  zt_sys (d_t d') = zt_sys (d_t d) -> F d'.
Section Frames.
  Context {rc : runConstT}.
  Variable nm : nat.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K : Z) (H : Z -> Z)
    (own : list (aptr * Z) -> PStateA -> Model -> Prop).
  #[local] Abbreviation db := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 K H own).
  #[local] Abbreviation vmp := (MokPrimSA.VMP nm B6 L6 B8 NL0 NA0 N0 Y0 K H own).
  Lemma keep {A} (m : MD PStateA aptr zt zobj A) : vmp m -> SysWfKeepD.KHS m ->
    forall X kb c F, stable F -> MokLogicSA.dspecT nm (db X kb c F) m (fun _ => db X kb c F).
  Proof.
    intros V S X kb c F Fs d ps mo R ar n (D & P & B).
    assert (V0 : MokPrimSA.vstable (MokPrimSA.vmeq d)).
    { intros d1 d2 E G. unfold MokPrimSA.vmeq in *. intuition congruence. }
    assert (I0 : MokPrimSA.vmeq d d) by (repeat split; reflexivity).
    pose proof (V X kb c _ V0 d ps mo R ar n (conj D (conj I0 B))) as T.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [exact T|exact (S (d_h d) (zt_sys (d_t d)) d ps (conj eq_refl eq_refl))]|].
    intros [[x d'] ps'] R' ar' mo' _ [(n' & J & D' & V' & B') [_ S']]. cbn [fst snd] in *.
    exact (ex_intro _ n' (conj J (conj D' (conj (Fs _ _ P V' S') B')))).
  Qed.
End Frames.
