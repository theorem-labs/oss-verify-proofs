(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import -(notations) DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipGetsRejected DslZlibDSA SysState SysAbsentOk ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DispatchSA LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA DriverRuntimeKitA GzEntA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof GzipGetsRejectedModelA GzipReadOperationA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA DriverRuntimeKitA DriverCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadDispatchOnAU BufferContractAU.
Local Open Scope Z_scope.
Module M := GzipGetsRejectedModelA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Definition selected (d:DS) g := exists i e, fst (M.Calc.hgetDA K_GZ d)=Some (i,e) /\
  h_p e=Some (ZO_gz g) /\ GzipGetsRejected.rejected g.
Definition covered (d:DS) := exists g,selected d g.
Definition status (d:DS) g := let '(b,dx):=M.Input.length_arg d in M.status (Z.of_N b) g dx.

Definition early (d:DS) (item:option gzst) : Prop :=
  match item with
  | None=>fst (M.Calc.hgetDA K_GZ d)=None
  | Some g=>exists i e,fst (M.Calc.hgetDA K_GZ d)=Some (i,e) /\ h_p e=Some (ZO_gz g) /\
      GzipGetsRejected.early (Z.of_N (fst (M.Input.length_arg d))) g
  end.
Definition early_result (d:DS) (item:option gzst) :=
  let '(b,dx):=M.Input.length_arg d in match item with
  | None=>retD DSL_SKIP dx | Some g=>M.status (Z.of_N b) g dx end.

Lemma selected_early d g : selected d g -> early d (Some g).
Proof. intros (i & e & pick & payload & reject);exists i,e;repeat split;auto. now right. Qed.

Definition covered_early (d:DS) := fst (M.Input.length_arg d)=0%N \/ exists item,early d item.

Lemma zero_covered (d:DS) : fst (M.Input.length_arg d)=0%N ->
  (forall e,In e (d_h d) -> h_kind e=K_GZ -> exists g,h_p e=Some (ZO_gz g)) -> exists item,early d item.
Proof.
  intros zero typed. pose proof (M.Select.selector d) as [_ table].
  destruct (fst (M.Calc.hgetDA K_GZ d)) as [[i e]|] eqn:pick;[|exists None;exact pick].
  destruct table as [index chosen]. pose proof (M.Select.selected_kind d i e pick) as kind.
  assert (inside:In e (d_h d)).
  { destruct (GzEntA.gz_entA_nthN_in (d_h d) i h_empty) as [yes|empty];rewrite <-chosen in *;[exact yes|].
    exfalso. rewrite empty in kind. discriminate kind. }
  destruct (typed e inside kind) as (g & payload).
  exists (Some g),i,e. split;[exact pick|]. split;[exact payload|]. left;now rewrite zero.
Qed.

Section Driver.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation model sc d := (DslRunD.dtD_step (DslZlibDSA.zlib_targetSA resv (ZArmsModelSA.ZSTEPSA resv sc)
  (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
  ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS) 43%N d).

Local Lemma equation sc d g s : SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  ArmSpecSA.dinv d -> selected d g -> model sc d s=status d g s.
Proof.
  intros cap inv (i & e & chosen & payload & reject).
  pose proof (M.dispatch resv sc d s i e g cap inv chosen payload reject) as actual.
  unfold status;destruct (M.Input.length_arg d);exact actual.
Qed.

Local Ltac status_row row computation continuation :=
  let statement:=eval hnf in row in
  let applied:=eval pattern computation in statement in
  lazymatch applied with ?contract _ => exact (contract continuation) end.

Definition asan_status (d:DS) (g:gzst) : Prop.
Proof. status_row (GzipReadOperationA.at_input resv 43%N d) (model AddrAS.d_sc_io d) (status d g). Defined.
Definition combined_status (d:DS) (g:gzst) : Prop.
Proof. status_row (GzipReadDispatchOnAU.on_input resv 43%N d) (model AddrAUS.d_sc_io d) (status d g). Defined.

Definition asan_for (d:DS) (prog:Monad.M ModelA.PStateA (Z*DS)):Prop.
Proof. status_row (GzipReadOperationA.at_input resv 43%N d) (model AddrAS.d_sc_io d) prog. Defined.
Definition combined_for (d:DS) (prog:Monad.M ModelA.PStateA (Z*DS)):Prop.
Proof. status_row (GzipReadDispatchOnAU.on_input resv 43%N d) (model AddrAUS.d_sc_io d) prog. Defined.
Local Ltac use_status sc ext service d g :=
  intros F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok top blk fp mem len frame fake inv room bits reserved gp0 tp0 frm cap gz kit;
  eapply (ext R _ (status d g));
  [intro;apply (equation sc d g);first [apply cap;lia|assumption]|eapply service;eassumption].

Theorem asan (service:forall d g, selected d g -> asan_status d g) :
  DispatchSA.dsl_step_call_stmtSA_for resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS
    ZSerS.ser_gzS ZSerS.ser_fdS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AInstanceFSA.AI_SA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit
    (fun _ _ _ d=>SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ covered d) 43%N.
Proof.
  eapply GzipReadOperationA.dispatch_at;[lia|]. intros d (g & select). specialize (service d g select).
  use_status constr:(AddrAS.d_sc_io) constr:(SA_A37_proof.implMDA_ext37 (A:=(Z*DS)%type)) service d g.
Qed.

Theorem combined (service:forall d g, selected d g -> combined_status d g) :
  DriverCallAU.call resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA
    AInstanceFSAU.AI_SA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit
    (fun _ _ _ d=>covered d) 43%N.
Proof.
  eapply GzipReadDispatchOnAU.dispatch_on;[lia|]. intros d (g & select). specialize (service d g select).
  use_status constr:(AddrAUS.d_sc_io) constr:(BufferContractAU.implMDA_ext37 (A:=(Z*DS)%type)) service d g.
Qed.
Lemma early_equation sc d item s : SysState.sysm_file_size (zt_sys (d_t d))<=SysState.FILE_MAX ->
  ArmSpecSA.dinv d -> early d item -> model sc d s=early_result d item s.
Proof.
  intros cap inv start. rewrite GzipModel.capped_step by (first [exact cap|lia]).
  destruct item as [g|].
  - destruct start as (i & e & pick & payload & guard).
    pose proof (M.operation_at resv sc d s i e g inv pick payload guard) as done.
    unfold early_result;destruct (M.Input.length_arg d);exact done.
  - rewrite M.missing by exact start. unfold early_result;destruct (M.Input.length_arg d);reflexivity.
Qed.

Local Ltac early_caller sc ext service d scope kinds :=
  intros F FB R s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 fr fc m
    ok top blk fp mem len frame fake inv room bits reserved gp0 tp0 frm cap gz kit;
  let pick:=fresh "pick" in let item:=fresh "item" in
  assert (pick:exists item,early d item) by
    (destruct scope as [zero|scoped];[|exact scoped];apply zero_covered;[exact zero|];
     intros e inside kind; destruct mem as (c & la & lib & er & opened);
     pose proof opened as (_ & _ & _ & _ & _ & _ & library & _);
     pose proof (kinds _ _ _ _ _ _ library inside) as (_ & _ & _ & _ & _ & _ & gz_kind & _);
     exact (proj1 gz_kind kind));
  destruct pick as (item & pick);specialize (service d item pick);
  eapply (ext R _ (early_result d item));
  [intro;apply (early_equation sc d item);first [apply cap;lia|assumption]|eapply service;eassumption].

Theorem asan_early (service:forall d item,early d item -> asan_for d (early_result d item)) :
  DispatchSA.dsl_step_call_stmtSA_for resv (ZArmsModelSA.ZSTEPSA resv AddrAS.d_sc_io)
    (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS
    ZSerS.ser_gzS ZSerS.ser_fdS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA AInstanceFSA.AI_SA
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.kit
    (fun _ _ _ d=>SysAbsentOk.sys_absent_ok (zt_sys (d_t d)) /\ covered_early d) 43%N.
Proof.
  apply GzipReadOperationA.dispatch_at;[lia|]. intros d scope.
  early_caller constr:(AddrAS.d_sc_io) constr:(SA_A37_proof.implMDA_ext37 (A:=(Z*DS)%type)) service d scope
    constr:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.ll_kindsA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.lib_lawsA_full).
Qed.

Theorem combined_early (service:forall d item,early d item -> combined_for d (early_result d item)) :
  DriverCallAU.call resv (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io) (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA
    AInstanceFSAU.AI_SA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit
    (fun _ _ _ d=>covered_early d) 43%N.
Proof.
  apply GzipReadDispatchOnAU.dispatch_on;[lia|]. intros d scope.
  early_caller constr:(AddrAUS.d_sc_io) constr:(BufferContractAU.implMDA_ext37 (A:=(Z*DS)%type)) service d scope
    constr:(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_kindsA _ _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full).
Qed.
End Driver.
