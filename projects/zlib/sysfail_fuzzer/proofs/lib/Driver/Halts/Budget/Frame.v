(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Specs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker.
Import ListNotations.

Definition unchanged_vm m r : Prop :=
  match r with CheckOk m' _ => m_vm m' = m_vm m | _ => True end.

Definition writes_vm (n : Z) := In n [214;215;216;222;226;233]%Z.
Definition arm_frame (c : CheckedArm) :=
  writes_vm (ca_no c) \/ forall i eff m, unchanged_vm m (ca_check c i eff m).

Lemma frame_returns eff r m es m' :
  m_vm m' = m_vm m -> unchanged_vm m (check_ret_only eff r m' es).
Proof.
  intros H. destruct eff as [x [|?] [|?] [|?] [|?] [|?]]; cbn [unchanged_vm check_ret_only]; try exact I.
  destruct (bv_eqb x r); [exact H|exact I].
Qed.

Lemma frame_copyins reads eff m c :
  unchanged_vm m c -> unchanged_vm m (check_copyins_after reads eff c).
Proof.
  destruct c; unfold check_copyins_after, check_copyins;
    destruct (access_ranges_eqb (eff_copyins eff) reads); cbn [unchanged_vm]; auto.
Qed.
Lemma frame_getname i lead path eff m c :
  unchanged_vm m c -> unchanged_vm m (check_getname_refusals i lead path eff m c).
Proof.
  destruct c; cbn [check_getname_refusals unchanged_vm]; auto. intros _.
  destruct eff as [r [|?] [|?] [|?] [|?] ci]; try exact I.
  destruct (_ && _)%bool; [reflexivity|exact I].
Qed.
Lemma frame_walk md i path eff m c :
  unchanged_vm m c -> unchanged_vm m (check_walk_refusals md i path eff m c).
Proof.
  destruct c; cbn [check_walk_refusals unchanged_vm]; auto. intros _.
  destruct (walk_reached md i m path); [|exact I].
  destruct eff as [r [|?] [|?] [|?] [|?] [|?]]; try exact I.
  destruct (errno_ret_in _ _); [reflexivity|exact I].
Qed.

Ltac frame_state :=
  cbv beta iota zeta;
  first [assumption | reflexivity |
    lazymatch goal with |- m_vm ?st = _ =>
      lazymatch st with
      | match ?d with _ => _ end => destruct d; frame_state
      | _ => let f := calc_head st in unfold f; frame_state
      end
    end].

Ltac frame_check :=
  cbv beta iota zeta;
  first [exact I | reflexivity |
    apply frame_returns; frame_state |
    apply frame_getname; frame_check |
    apply frame_walk; frame_check |
    apply frame_copyins; frame_check |
    lazymatch goal with |- unchanged_vm ?m ?c =>
      lazymatch c with
      | CheckOk _ _ => cbn [unchanged_vm]; frame_state
      | match ?d with _ => _ end =>
        lazymatch type of d with
        | check_result =>
            let H := fresh in assert (H : unchanged_vm m d) by frame_check;
            destruct d; cbn [unchanged_vm] in H; frame_check
        | _ => destruct d; frame_check
        end
      | _ => let f := calc_head c in unfold f; frame_check
      end
    end].

Ltac frame_case arm :=
  first [solve [left; vm_compute; tauto] |
    right; intros i eff m; cbn [arm ca_check]; frame_check].
