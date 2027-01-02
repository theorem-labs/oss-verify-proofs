(* SPDX-License-Identifier: MIT *)
(** * GzADrv.NbInstW — the word-form walk's no-bit premises at gzio's concrete instance

    GzAH/HarnessGoW's [NB_CC], [NB_OPS], [NB_CLOSE] and [NB_TAIL] ([GzA/ImplMAW.wnobits]: every path of the tree
    follows any refusal word and leaves it whole) at GzSt's records over E0's GzInst/GzModels (under PlainE0), for
    any node relation:
    - [wnobits] is the nobits form, so each one is GzADrv/NoBitsH's [nobits_of_nou] at GzADrv/NoBitsI's
      [nouM] facts;
    - NoBitsI needs the zlib models' init / end to be [nouM]: [nouM_gm_*] below, from GzModels' definitions (GzI/
      IInstance is unfolded by [red], as in GzADrv/NoOUD, since it is under PlainE0 before the Lib/Image unify and
      shared after it). *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import Gz.GzDefs Gz.GzOps Gz.GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzInst.GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzH.GzioDecode GzH.GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzM.MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import WPathA ImplMAW.
(* the equivalence stage's instance is E0's LIGHT one, PlainE0/GzInst/GzModelsL (the ROOT GzW/DInstance
   deflate, IInstance's light init / end, an inflate that never runs), as E0's rows and GzEq/PDInst's inflate stub;
   PlainE0/GzInst/GzModels is the FULL instance (IRealS), not the one named here *)
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst Require GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require Import GzADrv.NoBitsG GzADrv.NoBitsH GzADrv.NoBitsI.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.ITree.Exc.
Open Scope Z_scope.

Module GM := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.PlainE0.GzInst.GzModelsL.
Module PDI := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzW.DInstance.

(** Unfold the head constant of the [nouM] argument once. *)
Local Ltac red_arg := match goal with |- nouM ?t => let t' := eval red in t in change (nouM t') end.

Local Ltac nou_step :=
  match goal with
  | |- nouM (mbind _ _) => apply nouM_bind; [| intro]
  | |- nouM (mret _) => apply nouM_ret
  | |- nouM munr => apply nouM_unr
  | |- nouM (mpick _) => apply nouM_pick
  | |- nouM (if ?b then _ else _) => destruct b
  | |- nouM (match ?x with _ => _ end) => destruct x
  | |- nouM (let _ := _ in _) => cbv zeta
  | |- nouM (PDI.ofree _ _) => unfold PDI.ofree
  | |- nouM (PDI.ofresh _ _ _) => unfold PDI.ofresh
  | |- _ => solve [eauto with nou]
  end.
Local Ltac nou := repeat nou_step.

Section Models.
Context {CE__ : Ceiling}.

Lemma nouM_gm_d_init2 : forall lv sg, nouM (GM.gm_d_init2 lv sg).
Proof. intros lv sg. unfold GM.gm_d_init2, PDI.gd_init2_of. nou. Qed.

Lemma nouM_gm_d_end : forall d, nouM (GM.gm_d_end d).
Proof. intros d. unfold GM.gm_d_end, PDI.gd_end_of. nou. Qed.

Lemma nouM_gm_i_init2 : nouM GM.gm_i_init2.
Proof. unfold GM.gm_i_init2. red_arg. nou. Qed.

Lemma nouM_gm_i_end : forall i, nouM (GM.gm_i_end i).
Proof. intros i. unfold GM.gm_i_end. red_arg. nou. Qed.

(** run_ops_p's inflate premise (GzADrv/NoBitsI's Ni_inflate); the light instance's
    inflate is a return (GzModelsL.gm_i_inflate). *)
Lemma nouM_gm_i_inflate : forall i inb ao, nouM (GM.gm_i_inflate i inb ao).
Proof. intros i inb ao. unfold GM.gm_i_inflate. nou. Qed.

End Models.

Section NbW.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable out : list Z -> Monad.M GSt unit.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Local Notation gops := (gzops GM.gm_strerror vsnprintf GM.gm_d_init2 GM.gm_d_deflate GM.gm_d_reset GM.gm_d_params
                               GM.gm_d_end GM.gm_i_init2 GM.gm_i_inflate GM.gm_i_reset GM.gm_i_end).
Local Notation hops := (hzops out).

#[local] Hint Resolve nouM_gm_d_init2 nouM_gm_d_end nouM_gm_i_init2 nouM_gm_i_end : nou.





End NbW.
