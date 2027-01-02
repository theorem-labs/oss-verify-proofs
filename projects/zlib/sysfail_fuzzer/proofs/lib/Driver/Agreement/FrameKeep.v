(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SysWfKeepD.
Section Frame.
  Context {St ptr : Type}.
  #[local] Abbreviation md := (MD St ptr zt zobj).
  #[local] Abbreviation hold := (@KHS St ptr _).
  Variables (get_so : St -> Stdio.stdout_st) (set_so : Stdio.stdout_st -> St -> St).
  Lemma frame_header : hold frame_hdrD.
  Proof. intros h S. unfold frame_hdrD. apply KHSa_pure; intros d; destruct (hdrZ _ _ ) as [[? ?] ?]; reflexivity. Qed.
  Lemma account op n : hold (accountD op n).
  Proof. intros h S. unfold accountD. apply KHSa_modify; intros d; cbv zeta;
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity. Qed.
  Lemma sequence {A} n (f : N -> md A) : (forall i, KHS (f i)) -> KHS (mrep n f).
  Proof.
    intros H h S. unfold mrep. generalize 0%N as i. generalize (@nil A) as acc.
    induction (N.to_nat n) as [|k IH]; intros acc i; cbn [mrep_aux]; [apply KHSa_ret|].
    apply KHSa_bind; [apply H|intros; apply IH].
  Qed.
  Variable tgt : DslTargetD St ptr zt zobj.
  Hypothesis ser : forall k p n, hold (dtD_serialize tgt k p n).
  Local Ltac vm_atom :=
    lazymatch goal with
    | |- KHSa _ _ (bindD _ _) => apply KHSa_bind; [|intros ?]
    | |- KHSa _ _ (ret _) => apply KHSa_ret
    | |- KHSa _ _ getD => apply KHSa_get
    | |- KHSa _ _ (modify _) => apply KHSa_modify; intros; reflexivity
    | |- KHSa _ _ (if ?b then _ else _) => destruct b
    | |- KHSa _ _ (match ?x with Some _ => _ | None => _ end) => destruct x
    | |- KHSa _ _ (dsl_vnote _ _ _ _) => apply KHSa_of, KHS_vnote_v
    | |- KHSa _ _ dsl_u8 => apply KHSa_of, KHS_u8
    | |- KHSa _ _ dsl_u32 => apply KHSa_of, KHS_u32
    | |- KHSa _ _ dsl_u64 => unfold dsl_u64
    | |- KHSa _ _ tget => apply KHSa_of, KHS_tget
    | |- KHSa _ _ (handle_at _) => apply KHSa_of, KHS_handle_at
    | |- KHSa _ _ (dtD_serialize _ _ _ _) => apply KHSa_of, ser
    | |- KHSa _ _ fr_avail => apply KHSa_pure; intros; reflexivity
    | |- KHSa _ _ chk_enter => unfold chk_enter
    | |- KHSa _ _ chk_fail => unfold chk_fail
    end.
  Lemma snap_slot i : hold (snap_slotD get_so set_so tgt i).
  Proof. intros h S. unfold snap_slotD. repeat vm_atom. Qed.
  Lemma snap : hold (dsl_snapD get_so set_so tgt).
  Proof. intros h S. unfold dsl_snapD. repeat first [vm_atom|lazymatch goal with |- KHSa _ _ (mrep _ _) => apply KHSa_of, sequence, snap_slot end]. Qed.
  Lemma check sub : hold (vop_checkD get_so set_so tgt sub).
  Proof. intros h S. unfold vop_checkD. cbv zeta. repeat vm_atom. Qed.
  Lemma virtual_operation : hold (dsl_vopD get_so set_so tgt).
  Proof. intros h S. unfold dsl_vopD. repeat first [vm_atom|lazymatch goal with |- KHSa _ _ (dsl_snapD _ _ _) => apply KHSa_of, snap | |- KHSa _ _ (vop_checkD _ _ _ _) => apply KHSa_of, check end]. Qed.
End Frame.
Lemma serialize {St ptr} get_so set_so sd si sg sf k p n :
  @KHS St ptr _ (z_serS get_so set_so sd si sg sf k p n).
Proof.
  intros h S. unfold z_serS. destruct p as [o|]; [destruct o|]; cbv beta iota;
    repeat first [apply KHSa_of, KHS_refuse | apply KHSa_of, KHS_tget | khs_step].
Qed.
