(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
Import -(notations) ZIface DeflateState.
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DeflatePushFiling.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require DeflateNewModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdNoGuardU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateGz.
Module Filing := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DeflatePushFiling.
Local Open Scope Z_scope.
Local Open Scope dmd_scope.

Section Push.
Context {rc : runConstT}.
Variable resv : list (Z*Z).
#[local] Abbreviation M := (MD PStateA AsanCtrl.aptr zt zobj).
#[local] Abbreviation stage := (stageD (St:=PStateA) (ptr:=AsanCtrl.aptr)).

Definition after_input (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (inb : list Z) : M Z :=
  ltac:(let body := eval unfold op_def_push_r2 in (op_def_push_r2 (amallocD resv) afreeD psa_so set_so_psa) in
    lazymatch body with bindD _ ?after =>
      let selected := eval cbv beta iota zeta in (after (Some (slot,hn,z,ds))) in
      lazymatch selected with bindD _ (fun t => if _ then _ else bindD _ ?resume) => exact (resume inb) end
    end).

Definition live slot hn z ds : M Z :=
  inb <- stage SC_IN K_RAW ;; after_input slot hn z ds inb.

Definition after_want (w : option defh) : M Z :=
  t <- tget ;;
  match w with
  | None => ret DSL_SKIP
  | Some (slot, hn, z, ds) =>
      if negb (zt_in_ok t && zt_out_ok t) then ret DSL_SKIP else live slot hn z ds
  end.

Lemma split :
  op_def_push_r2 (amallocD resv) afreeD psa_so set_so_psa =
    (w <- want_def (amallocD resv) afreeD psa_so set_so_psa ;; after_want w).
Proof. reflexivity. Qed.

Lemma ready slot hn z ds d :
  zt_in_ok (d_t d) = true -> zt_out_ok (d_t d) = true ->
  after_want (Some (slot, hn, z, ds)) d = live slot hn z ds d.
Proof.
  intros i o. change ((if negb (zt_in_ok (d_t d) && zt_out_ok (d_t d)) then retD DSL_SKIP else live slot hn z ds) d = live slot hn z ds d).
  rewrite i, o. reflexivity.
Qed.
End Push.



#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
Definition operands (d:DS) : (N*N)*DS :=
  let '(lo,d1):=DeflateNewModel.draw d in
  let '(hi,d2):=DeflateNewModel.draw d1 in
  let '(fl,dc):=DeflateNewModel.choice 7 d2 in
  (((Z.to_N (lo+256*hi) mod 16385)%N,fl),dc).

Section Resume.
Context {rc:runConstT} (resv:list (Z*Z)) (slot:N) (hn:Z) (z:zstrm) (ds:deflate_state) (input:list Z).
Definition after_operands (capacity choice:N) : MD PStateA AsanCtrl.aptr zt zobj Z :=
  ltac:(let body := eval cbv beta iota zeta delta [after_input] in (after_input resv slot hn z ds input) in
    lazymatch body with bindD _ ?take_flush =>
      let flush := eval cbv beta iota zeta in (take_flush capacity) in
      lazymatch flush with bindD _ ?resume => exact (resume choice) end end).

Lemma resume d cap fl dc s : operands d=((cap,fl),dc) ->
  after_input resv slot hn z ds input d s=after_operands cap fl dc s.
Proof.
  change (operands d=((cap,fl),dc) ->
    let lo:=DeflateNewModel.draw d in let hi:=DeflateNewModel.draw (snd lo) in
    bindD (DslPrimD.dsl_choice 7) (after_operands (Z.to_N (fst lo+256*fst hi) mod 16385)%N)
      (snd hi) s=after_operands cap fl dc s).
  cbv zeta. rewrite DeflateNewModel.choice_bind. unfold operands.
  destruct (DeflateNewModel.draw d) as (lo & d1);cbn [fst snd].
  destruct (DeflateNewModel.draw d1) as (hi & d2);cbn [fst snd].
  destruct (DeflateNewModel.choice 7 d2) as (f & dx);cbn [fst snd].
  intro e;injection e as <- <- <-;reflexivity.
Qed.
End Resume.

Local Lemma draw_state d v dx :
  DeflateNewModel.draw d=(v,dx) -> Filing.Driver.dinv d -> Filing.Table.ztinv d ->
  Filing.Driver.dinv dx /\ Filing.Table.ztinv dx /\ d_h dx=d_h d /\ d_t dx=d_t d.
Proof.
  intros read di table. unfold DeflateNewModel.draw in read.
  destruct (Z.leb_spec (d_fe d) (d_pc d)) as [end_frame|room];injection read as _ <-.
  - exact (conj di (conj table (conj eq_refl eq_refl))).
  - split;[|exact (conj table (conj eq_refl eq_refl))].
    destruct di as [wf live arena empty bytes ids]. destruct wf;constructor;
      [constructor| | | | |];cbn in *;first [assumption|lia].
Qed.

Definition public_result d slot hn z ds (input:list Z) : Prop :=
  let '(cap,choice,dc):=operands d in
  let hd:=DslZlib.hd_lookup (zt_heads (d_t dc)) (ds_gzhead ds) in
  let flush:=ZArmsGen.def_flushes choice in
  (ds_gzhead ds<>0 -> In (ds_gzhead ds) (map fst (zt_heads (d_t dc)))) /\
  Filing.Budget.Pdef (d_t dc) z ds /\ 0<=Z.of_N cap<=16384 /\ Z_NO_FLUSH<=flush<=Z_TREES /\
  ZArmsD.dslp_deflate_bad hd ds (zlength input) (Z.of_N cap) flush=false /\
  let '(ds',zr):=DeflateGz.deflate_gm hd ds (mkZCall input (Z.of_N cap) z) flush in
  Filing.outcome dc slot hn ds ds' zr.

Lemma public_at_input d slot hn z ds input :
  Filing.Driver.dinv d -> Filing.Table.ztinv d -> (slot<16)%N ->
  nthN slot (d_h d) h_empty={|h_kind:=DslZlib.K_DEF;h_p:=Some (ZO_def z ds);h_n:=hn|} ->
  (ds_gzhead ds<>0 -> In (ds_gzhead ds) (map fst (zt_heads (d_t d)))) ->
  Filing.Budget.Pdef (d_t d) z ds -> public_result d slot hn z ds input.
Proof.
  intros di table small held member facts. unfold public_result,operands,DeflateNewModel.choice.
  destruct (DeflateNewModel.draw d) as (lo & d1) eqn:lo_read.
  destruct (draw_state _ _ _ lo_read di table) as (di1 & t1 & h1 & s1).
  destruct (DeflateNewModel.draw d1) as (hi & d2) eqn:hi_read.
  destruct (draw_state _ _ _ hi_read di1 t1) as (di2 & t2 & h2 & s2).
  destruct (DeflateNewModel.draw d2) as (byte & dc) eqn:fl_read.
  destruct (draw_state _ _ _ fl_read di2 t2) as (di3 & t3 & h3 & s3).
  rewrite s3,s2,s1. split;[exact member|]. split;[exact facts|].
  split.
  - split;[apply N2Z.is_nonneg|].
    apply Z.lt_succ_r. change (Z.of_N (Z.to_N (lo+256*hi) mod 16385)<Z.of_N 16385).
    apply N2Z.inj_lt,N.mod_lt;discriminate.
  - split;[apply Filing.Budget.def_flushes_range|]. pose proof facts as (_ & rdi & _).
    split;[exact (ZdNoGuardU.rdi_deflate_bad_false _ ds z _ _ _ rdi)|].
    rewrite <-s1,<-s2,<-s3.
    destruct (DeflateGz.deflate_gm _ _ _ _) as (ds' & zr) eqn:result.
    exact (Filing.filed dc slot hn z ds input (Z.to_N (lo+256*hi) mod 16385)%N
      (Z.to_N byte mod 7)%N ds' zr di3 t3 small ltac:(now rewrite h3,h2,h1) rdi result).
Qed.
