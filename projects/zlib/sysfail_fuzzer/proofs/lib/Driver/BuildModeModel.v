(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require build_mode_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u32 PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A35_proof.
Import ListNotations.
Local Open Scope Z_scope.

Module Input := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u32.
Section Mode.
  Context {St ptr:Type}.
  Local Notation DS := (dstate ptr zt zobj).
  #[local] Abbreviation operands d := (to_bytes (d_prog d)).
  #[local] Abbreviation read d := (Input.obyte (d_fe d) (operands d) (d_pc d)).
  #[local] Abbreviation model d := (build_mode_siteSU.build_mode_funU (d_fe d) (operands d) (d_pc d)).

  Lemma choice (d:DS) n : Forall (fun b=>0<=b<256) (d_prog d) -> 0<=d_pc d ->
    (0<n)%N -> @dsl_choice St ptr zt zobj n d =
    mret ((Z.to_N (fst (read d)) mod n)%N,sd_pc d (snd (read d))).
  Proof.
    intros bytes pc pos. apply functional_extensionality;intro st.
    unfold dsl_choice,dsl_u8,bindD,pureD. rewrite mbind_mret.
    unfold Input.obyte. destruct (Z.ltb_spec (d_pc d) (d_fe d)) as [more|done].
    - rewrite (proj2 (Z.leb_gt _ _) more). cbn [fst snd]. rewrite PA_fr_lib.zbyte_at_to_bytes by assumption.
      assert (nz:(n=?0)%N=false) by (apply N.eqb_neq;lia). rewrite nz. reflexivity.
    - rewrite (proj2 (Z.leb_le _ _) done). cbn [fst snd].
      assert (nz:(n=?0)%N=false) by (apply N.eqb_neq;lia). rewrite nz. destruct d;reflexivity.
  Qed.

  Lemma extras (k:nat) (d:DS) : Forall (fun b=>0<=b<256) (d_prog d) -> 0<=d_pc d<=d_fe d ->
    let r:=build_mode_siteSU.bm_extrasU (d_fe d) (operands d) (d_pc d) k in
    @ZArmsD.gz_extrasD St ptr k d = mret (fst r,sd_pc d (snd r)).
  Proof.
    revert d. induction k as [|k IH];intros d bytes pc.
    - destruct d;reflexivity.
    - cbn [ZArmsD.gz_extrasD build_mode_siteSU.bm_extrasU]. unfold bindD at 1.
      rewrite choice by (assumption || lia).
      pose proof (Input.obyte_range (d_fe d) (operands d) (d_pc d) (proj2 pc)) as bounded.
      destruct (read d) as [b p] eqn:E. cbn [fst snd] in *.
      apply functional_extensionality;intro st. rewrite mbind_mret. cbn [fst snd].
      unfold bindD. rewrite IH by (assumption || (change (0<=p<=d_fe d);lia)).
      rewrite mbind_mret. change (d_fe (sd_pc d p)) with (d_fe d).
      change (d_prog (sd_pc d p)) with (d_prog d). change (d_pc (sd_pc d p)) with p.
      destruct (build_mode_siteSU.bm_extrasU (d_fe d) (operands d) p k) as [xs q].
      cbn [fst snd]. rewrite SU_A35_proof.nthN_znth35 by lia. destruct d;reflexivity.
  Qed.

  Theorem run (d:DS) : Forall (fun b=>0<=b<256) (d_prog d) -> 0<=d_pc d<=d_fe d ->
    @ZArmsD.gz_modeD St ptr d = mret (fst (model d),sd_pc d (snd (model d))).
  Proof.
    intros bytes pc. unfold ZArmsD.gz_modeD,build_mode_siteSU.build_mode_funU.
    unfold bindD at 1. rewrite choice by (assumption || lia).
    pose proof (Input.obyte_range (d_fe d) (operands d) (d_pc d) (proj2 pc)) as bound.
    destruct (read d) as [b p] eqn:E. cbn [fst snd] in *.
    apply functional_extensionality;intro st. rewrite mbind_mret. cbn [fst snd].
    unfold bindD at 1. rewrite choice by (assumption || (change (0<=p);lia) || lia).
    change (d_fe (sd_pc d p)) with (d_fe d). change (d_pc (sd_pc d p)) with p.
    change (d_prog (sd_pc d p)) with (d_prog d).
    pose proof (Input.obyte_range (d_fe d) (operands d) p ltac:(lia)) as bound2.
    destruct (Input.obyte (d_fe d) (operands d) p) as [b2 p2] eqn:E2. cbn [fst snd] in *.
    rewrite mbind_mret. cbn [fst snd]. unfold bindD at 1.
    rewrite extras by (assumption || (change (0<=p2<=d_fe d);lia)). rewrite mbind_mret.
    replace (sd_pc (sd_pc d p) p2) with (sd_pc d p2) by (destruct d;reflexivity).
    change (d_fe (sd_pc d p2)) with (d_fe d). change (d_pc (sd_pc d p2)) with p2.
    change (d_prog (sd_pc d p2)) with (d_prog d).
    rewrite SU_A35_proof.nat_mod35 by lia. change (Z.of_N 7) with 7.
    destruct (build_mode_siteSU.bm_extrasU (d_fe d) (operands d) p2 (Z.to_nat (b2 mod 7))) as [xs q].
    cbn [fst snd]. rewrite SU_A35_proof.nthN_znth35 by lia. destruct d;reflexivity.
  Qed.
End Mode.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
Module Byte := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.

Lemma cursor_pre a v payload q : Byte.u8_pre a v payload -> mv_pc v<=q<=mv_frame_end v ->
  Byte.u8_pre a (set_pc v q) payload.
Proof.
  intros (wf & al & low & cap & len & ix & last & base & disjoint) bound.
  pose proof (wf_pc v wf) as pc. pose proof (wf_frame_end v wf) as fe. unfold zu64 in pc,fe.
  split;[destruct wf;constructor;cbn;try assumption;unfold zu64;lia|].
  cbn;unfold VSIZE in *;repeat split;try assumption;lia.
Qed.

Lemma cursor_read v payload q :
  let r:=Input.obyte (mv_frame_end v) payload q in
  Byte.u8_val (set_pc v q) payload=fst r /\
  set_pc (set_pc v q) (Byte.u8_pc (set_pc v q))=set_pc v (snd r).
Proof.
  intros r. rewrite Input.u8_val_obyte, (Input.u8_pc_obyte _ payload).
  split;[reflexivity|destruct v;reflexivity].
Qed.
