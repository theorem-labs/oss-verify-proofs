(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepJ.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Definition grant (d:DS) p t :=
  sd_arena_calls (sd_live (sd_arena d ((p,t)::d_arena d)) (d_live d+t)) (N.succ (d_arena_calls d)).
Lemma granted d p t : d_pc d<=d_fe d -> mfSA 0 d (grant d p t).
Proof.
  intro pc. destruct (mf_reflA 0 d ltac:(lia) pc). constructor;first [assumption|exists [(p,t)];reflexivity|apply N.le_succ_diag_r].
Qed.
Definition cursor (d:DS) := if d_fe d<=?d_pc d then d else sd_pc d (d_pc d+1).
Lemma filed (d dk:DS) slot e : d_pc d<=d_fe d -> kill_frame_gz (hclr slot (cursor d)) dk ->
  mfSA GzCloseM.GZCLOSE_TICKS_S d (sd_h dk (set_nthN slot (d_h dk) e)).
Proof.
  intros pc [state sub ticks]. pose proof (mf_reflA GzCloseM.GZCLOSE_TICKS_S d ltac:(unfold GzCloseM.GZCLOSE_TICKS_S;lia) pc) as base.
  remember (d_alloc_n dk) as n eqn:T. rewrite state at 1. destruct base.
  unfold cursor in *. destruct (d_fe d<=?d_pc d) eqn:C;[apply Z.leb_le in C|apply Z.leb_gt in C];
    constructor;first [assumption|exact ticks|change (d_pc d<=d_pc d+1<=d_fe d);lia].
Qed.
