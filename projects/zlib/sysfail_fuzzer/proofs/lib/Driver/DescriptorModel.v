(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require InputByteModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A36_walk.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation OP := (MD PStateA AsanCtrl.aptr zt zobj Z).
#[local] Abbreviation operand d c := (U_u8.u8_val c (to_bytes (d_prog d))).
#[local] Abbreviation next d c := (sd_pc d (U_u8.u8_pc c)).
Definition number (b:Z) (n:N) := (Z.to_N b mod n)%N.
Lemma unsigned_number b n : 0<=b -> Z.of_N (number b n)=b mod Z.of_N n.
Proof. intros bound. unfold number. rewrite N2Z.inj_mod, Z2N.id by exact bound. reflexivity. Qed.

Definition pool_fd (n:N) :=
  if Z.of_N n <? FD_BASE then Z.of_N n+FD_BASE+NFD else Z.of_N n.
Lemma pool_fd_byte b : 0<=b -> pool_fd (number b 16)=SU_A36_walk.fd_src1 b.
Proof.
  intros bound. unfold pool_fd,SU_A36_walk.fd_src1. rewrite unsigned_number by exact bound.
  unfold FD_BASE,NFD. replace (b mod 16+3+64) with (b mod 16+67) by lia. reflexivity.
Qed.
Lemma direct_fd_byte b : 0<=b -> FD_BASE+Z.of_N (number b (Z.to_N NFD))=SU_A36_walk.fd_src3 b.
Proof.
  intros bound. unfold SU_A36_walk.fd_src3. rewrite unsigned_number by exact bound.
  change (3+b mod 64=b mod 64+3). lia.
Qed.

Section Choice.
Context {rc:RunConst.runConstT} (resv:list (Z*Z)).
#[local] Abbreviation operation := (@GzCfgArmsS.op_gz_dopen PStateA AsanCtrl.aptr (amallocD resv) afreeD psa_so set_so_psa).
Definition after_fd : N -> option Z -> OP :=
  ltac:(let t := eval cbv beta delta [GzCfgArmsS.op_gz_dopen] in operation in
        lazymatch t with bindD _ (fun src => bindD _ (@?k src)) => exact k end).
Definition after_source : N -> OP :=
  ltac:(let t := eval cbv beta delta [GzCfgArmsS.op_gz_dopen] in operation in
        lazymatch t with bindD _ ?k => exact k end).

Lemma read_choice hp n (d:DS) c pay cfg : vm_rel hp pay cfg d c -> vm_wf d -> (n<>0)%N ->
  dsl_choice n d=mret (number (operand d c) n,next d c) (St:=PStateA).
Proof.
  intros rel wf nz. apply functional_extensionality;intro s.
  exact (InputByteModel.choice_model hp n d c pay cfg s rel wf nz).
Qed.
Lemma source hp (d:DS) c pay cfg : vm_rel hp pay cfg d c -> vm_wf d ->
  operation d=after_source (number (operand d c) 4) (next d c).
Proof.
  intros rel wf. change (operation d) with (bindD (dsl_choice 4) after_source d).
  unfold bindD. rewrite (read_choice hp 4 d c pay cfg rel wf ltac:(discriminate)). reflexivity.
Qed.
Definition lookup (d:DS) (start:N) :=
  match DslState.hscan Lz (N.to_nat (DslState.DSL_HANDLES Lz)) 0 start K_FD (d_h d) with
  | Some i=>Some (i,nthN i (d_h d) h_empty)
  | None=>None
  end.
Lemma scan hp (d:DS) c pay cfg : vm_rel hp pay cfg d c -> vm_wf d ->
  dsl_hget Lz K_FD d=mret (lookup (next d c) (number (operand d c) 16),next d c) (St:=PStateA).
Proof.
  intros rel wf. unfold dsl_hget,bindD.
  change (DslState.DSL_HANDLES Lz) with 16%N.
  rewrite (read_choice hp 16 d c pay cfg rel wf ltac:(discriminate)).
  apply functional_extensionality;intro s. rewrite mbind_mret. cbn [fst snd]. unfold pureD,lookup.
  change (DslState.DSL_HANDLES Lz) with 16%N.
  destruct (DslState.hscan Lz (N.to_nat 16) 0 (number (operand d c) 16) K_FD (d_h (next d c)));reflexivity.
Qed.
Definition stored (w:option (N*handle zobj)) :=
  match w with Some (_,e) => match h_p e with Some _=>Some (h_n e)|None=>None end|None=>None end.
Lemma handle (d:DS) w dx : dsl_hget Lz K_FD d = mret (w,dx) (St:=PStateA) ->
  after_source 0 d=after_fd 0 (stored w) dx.
Proof.
  intros read. change (after_source 0 d) with (bindD (bindD (dsl_hget Lz K_FD) (fun e=>retD (stored e))) (after_fd 0) d).
  unfold bindD. rewrite read. reflexivity.
Qed.
Lemma one hp (d:DS) c pay cfg : vm_rel hp pay cfg d c -> vm_wf d -> 0<=operand d c ->
  after_source 1 d=after_fd 1 (Some (SU_A36_walk.fd_src1 (operand d c))) (next d c).
Proof.
  intros rel wf bound.
  change (after_source 1 d) with
    (bindD (bindD (dsl_choice 16) (fun n=>retD (Some (pool_fd n)))) (after_fd 1) d).
  unfold bindD. rewrite (read_choice hp 16 d c pay cfg rel wf ltac:(discriminate)).
  rewrite <- pool_fd_byte by exact bound. reflexivity.
Qed.
Lemma two (d:DS) : after_source 2 d=after_fd 2 (Some (-1)) d.
Proof. reflexivity. Qed.
Lemma three hp (d:DS) c pay cfg : vm_rel hp pay cfg d c -> vm_wf d -> 0<=operand d c ->
  after_source 3 d=after_fd 3 (Some (SU_A36_walk.fd_src3 (operand d c))) (next d c).
Proof.
  intros rel wf bound.
  change (after_source 3 d) with (bindD (bindD (dsl_choice (Z.to_N NFD))
    (fun n=>retD (Some (FD_BASE+Z.of_N n)))) (after_fd 3) d).
  unfold bindD. rewrite (read_choice hp (Z.to_N NFD) d c pay cfg rel wf ltac:(discriminate)).
  rewrite <- direct_fd_byte by exact bound. reflexivity.
Qed.
End Choice.
