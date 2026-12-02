(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateAllocationModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_mut P_mut_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DriverDFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A27_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
Import -(notations) DslBytes DslState DslZlibS.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).

Definition span wanted position length :=
  if wanted-position <? length then wanted-position else length.

Definition result (mode:N) (copy:list Z) (n off len:Z) (mask:N) (d:DS) :=
  let pos:=off mod n in
  let length:=1+len mod n in
  if (mode=?0)%N then
    let old:=nthN (Z.to_N pos) copy 0 in
    ((set_nthN (Z.to_N pos) copy (Z.lxor old (1+Z.of_N mask)),0),d)
  else if (mode=?2)%N then
    let k:=span (MutateAllocationModel.requested mode off n) pos length in
    let '(fresh,dx):=ArmKitM1SA.fillDA (Z.to_N k) d in
    ((firstn (Z.to_nat pos) copy ++ fresh ++ skipn (Z.to_nat (pos+k)) copy,k),dx)
  else ((copy,length),d).

Section Model.
Context {rc:runConstT} (resv:list (Z*Z)).



Definition finish (bit:bool) (mode:N) (n off:Z) (mask:N) :
  (list Z*Z) -> DS -> Monad.M PStateA (Z*DS) :=
  ltac:(let body:=eval cbv beta iota zeta delta [MutateAllocationModel.copy_result] in
    (MutateAllocationModel.copy_result resv bit mode [] n off 0 mask (Some [])) in
    lazymatch body with bindD _ ?k => exact k end).

Lemma run bit mode bs n off len mask copy d s :
  MutateAllocationModel.copy_result resv bit mode bs n off len mask (Some copy) d s =
    let output:=result mode copy n off len mask d in
    finish bit mode n off mask (fst output) (snd output) s.
Proof.
  unfold MutateAllocationModel.copy_result,result,finish. cbv beta zeta.
  destruct (mode=?0)%N;[reflexivity|]. destruct (mode=?2)%N;[|reflexivity].
  unfold bindD at 1 2. unfold mbind at 1 2. rewrite ArmKitM1SA.dsl_fill_runA.
  unfold span,MutateAllocationModel.requested.
  match goal with |- context [ArmKitM1SA.fillDA ?k d] => destruct (ArmKitM1SA.fillDA k d) end;reflexivity.
Qed.
End Model.

Lemma shape mode bs n off len mask d :
  n=zlength bs -> 0<n -> 0<=off<65536 -> 0<=len<65536 -> (mask<255)%N ->
  Forall (fun b=>0<=b<256) bs ->
  let wanted:=MutateAllocationModel.requested mode off n in
  let copy:=firstn (Z.to_nat wanted) bs in
  let '(bytes,reported,dx):=result mode copy n off len mask d in
  zlength bytes=wanted /\ Forall (fun b=>0<=b<256) bytes /\
    ((mode=2)%N -> 1<=reported<=n-off mod n).
Proof.
  intros size positive off_bound len_bound mask_bound valid wanted copy.
  pose proof (MutateAllocationModel.bounds mode off n off_bound positive) as [_ want]. fold wanted in want.
  assert (length_copy:zlength copy=wanted).
  { unfold copy,zlength. rewrite SU_A27_H.firstn_len27U;lia. }
  assert (copy_valid:Forall (fun b=>0<=b<256) copy) by (apply DriverDFacts.bytes_ok_firstn;exact valid).
  unfold result. destruct (N.eqb_spec mode 0) as [->|nonzero].
  - rewrite PA_mut.zlength_set_nthN. split;[exact length_copy|]. split;[now apply SU_A27_H.flip_ok27U;try lia|discriminate].
  - destruct (N.eqb_spec mode 2) as [->|other].
    2:{ split;[exact length_copy|]. split;[exact copy_valid|]. intro same;exfalso;exact (other same). }
    change (MutateAllocationModel.requested 2 off n) with n in *. set (pos:=off mod n).
    set (k:=span n pos (1+len mod n)).
    assert (pk:0<=pos<n) by (apply Z.mod_pos_bound;lia).
    assert (range:1<=k<=n-pos).
    { pose proof (Z.mod_pos_bound len n positive). unfold k,span. destruct (Z.ltb_spec (n-pos) (1+len mod n));lia. }
    unfold ArmKitM1SA.fillDA.
    pose proof (P_mut_model.fill_bytes_length (N.to_nat (Z.to_N k)) (d_rng d)) as fresh_len.
    pose proof (ByteFacts.fill_bytes_ok (N.to_nat (Z.to_N k)) (d_rng d) [] (Forall_nil _)) as fresh_valid.
    change (Forall (fun b=>0<=b<256) (fst (fill_bytes (N.to_nat (Z.to_N k)) (d_rng d) []))) in fresh_valid.
    destruct (fill_bytes (N.to_nat (Z.to_N k)) (d_rng d) []) as [fresh x]. cbn [fst] in fresh_len,fresh_valid.
    split.
    + unfold zlength. rewrite SU_A27_H.fill_len27U;first [exact length_copy|now rewrite fresh_len, Z_N_nat|lia].
    + split;[apply SU_A27_H.fill_ok27U;assumption|intros _;exact range].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRepA.
Lemma fill_result bytes n off len mask (d:DS) :
  0<n -> zlength bytes=n -> Forall (fun b=>0<=b<256) bytes -> ArmSpecSA.dinv d ->
  let pos:=off mod n in let width:=span n pos (1+len mod n) in
  let '(fresh,seed):=fill_bytes (Z.to_nat width) (d_rng d) [] in
  let out:=firstn (Z.to_nat pos) bytes++fresh++skipn (Z.to_nat (pos+width)) bytes in
  result 2 bytes n off len mask d=((out,width),sd_rng d seed) /\
  zlength out=n /\ Forall (fun b=>0<=b<256) out /\ 0<=seed<2^64 /\
  ArmSpecSA.dinv (sd_rng d seed) /\ ArmKitPA.mfSA 0 d (sd_rng d seed).
Proof.
  intros nr size typed valid pos width.
  pose proof (Z.mod_pos_bound off n nr) as off_bound. fold pos in off_bound.
  assert (width_bound:0<=width<=n-pos).
  { pose proof (Z.mod_pos_bound len n nr). unfold width,span. destruct (Z.ltb_spec (n-pos) (1+len mod n));lia. }
  pose proof (KitFacts.fill_bytes_rng (Z.to_nat width) (d_rng d) [] (vw_rng _ (ArmSpecSA.di_wf _ valid))) as seed_bound.
  pose proof (ByteFacts.fill_bytes_ok (Z.to_nat width) (d_rng d) [] (Forall_nil _)) as fresh_typed.
  change (Forall (fun b=>0<=b<256) (fst (fill_bytes (Z.to_nat width) (d_rng d) []))) in fresh_typed.
  pose proof (P_mut_model.fill_bytes_length (Z.to_nat width) (d_rng d)) as fresh_length.
  destruct (fill_bytes (Z.to_nat width) (d_rng d) []) as [fresh seed] eqn:draw.
  cbn [fst snd] in seed_bound,fresh_typed,fresh_length. intros out.
  split.
  - unfold result. cbn [N.eqb]. change (MutateAllocationModel.requested 2 off n) with n. fold pos width.
    unfold ArmKitM1SA.fillDA. rewrite Z_N_nat,draw. reflexivity.
  - split.
    + unfold out,zlength. rewrite SU_A27_H.fill_len27U;first [exact size|exact fresh_length|lia].
    + split;[unfold out;apply SU_A27_H.fill_ok27U;assumption|]. split;[exact seed_bound|]. split.
      * destruct valid as [wf live bounds handles valid_bytes ids]. destruct wf;constructor;[constructor| | | | |];cbn in *;assumption||lia.
      * pose proof (ArmKitPA.mf_reflA 0 d ltac:(lia) (proj1 (proj2 (vw_cur _ (ArmSpecSA.di_wf _ valid))))) as frame.
        destruct frame;constructor;assumption.
Qed.
