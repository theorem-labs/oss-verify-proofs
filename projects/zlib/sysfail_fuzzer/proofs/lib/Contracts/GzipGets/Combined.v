(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS ZHooksS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require EntryCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Resource Ports Sink Slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGets Require Import Site.
Module A := ArmStmtSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Definition domain := DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj -> GzStateS.gzst -> Prop.
Variable cases : domain.
Definition native := EntryCombined.call_for resv cases.

#[local] Abbreviation caller := (@entry A.actxA).
Ltac statement_at t :=
  let args := arguments_of t in at_arguments native args.

Definition pre (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.
Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.

Definition client (t : caller) :=
  A.aclientA AInstanceFSAU.AI_SA (A.arm_ctxA (arm t) (base t)) (A.winArmSAU (arm t) (base t)).
Definition abi : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.fstepS
    resv world range process machine memory
    (fun t (p : program) => p GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL (stream t)))
    (fun t => read (stream t) (Z.of_N (length_arg t))) client (fun _ _ => False) pre post _).
  intros t [[[[[value g] d] st] rng] ms] H.
  hnf in H. cbn [fst snd] in H.
  repeat match type of H with
  | ex _ => destruct H as [? H]
  | _ /\ _ => destruct H as [? H]
  end.
  unfold EntryCombined.returned_regs in H.
  Operation.expose_memory H ms.
  apply Preserve.preserve. intros a Range Client _.
  match goal with K : A.presFA _ _ _ _ _ |- _ => exact (proj1 (K a Range Client)) end.
Defined.

Definition image : layout.
Proof.
  refine (Sink.bind observe abi DAUSImg.psegsAUS (fun _ => AddrAUS.d_sc_io) (fun _ => 32769)
    (fun _ => Resource.own (Sink.room DAUSImg.psegsAUS AddrAUS.d_sc_io 32769))
    (fun out => fst (fst (fst (fst out)))) _ (fun _ _ h => h) _).
  - intro t. change (Hooked.valid abi t) with (pre t).
    cbv beta iota zeta delta [pre EntryCombined.state A.MemInvAc A.sbufs_cellsA].
    Slot.owned DAUSImg.psegsAUS constr:(AddrAUS.d_sc_io) (memory t).
  - intros t [[[[[value g] d] st] rng] ms] H.
    hnf in H. cbn [fst snd] in H.
    repeat match type of H with
    | ex _ => destruct H as [? H]
    | _ /\ _ => destruct H as [? H]
    end.
    unfold EntryCombined.returned_regs in H. Operation.expose_memory H ms.
    destruct value as [xs|]; [|exact I]. apply Sink.clip.
    match goal with L : ShadowSite.line _ _ _ _ |- _ => exact (proj2 (proj2 (proj2 L))) end.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  let args := arguments_of t in GzipShadow.specialize_at Run args Valid.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until ms.
  pose (t := @here A.actxA F FB R d0 d s m c sv i e g p b fc ms).
  pack_premises ltac:(fun facts => exact (Ports.lower _ _ H t facts)).
Qed.
End Adapter.
