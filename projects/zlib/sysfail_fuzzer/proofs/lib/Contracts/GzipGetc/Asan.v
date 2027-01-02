(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS ZHooksS GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipGetcIndexedSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Remember.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Slot SlotAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipGetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipGetc Require Import Site.
Module A := ArmStmtSA.
Inductive route := Regular | Indexed.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable cases : SysState.sysS -> list (DslState.handle DslZlibS.zobj) -> Prop.
Definition native way :=
  match way with
  | Regular => GzipGetcSiteA.call_with resv cases
  | Indexed => GzipGetcIndexedSiteA.call_with resv cases
  end.
#[local] Abbreviation caller := (@entry A.actxA).
Ltac statement_at way t :=
  let args := arguments_of t in at_arguments (native way) args.

Definition pre (way : route) (t : caller) : Prop.
Proof.
  destruct way.
  - let ty := statement_at Regular t in read_pre ty.
  - let ty := statement_at Indexed t in read_pre ty.
Defined.
Definition post (way : route) (t : caller) (out : @response result) : Prop.
Proof.
  destruct way.
  - let ty := statement_at Regular t in GzipShadow.read_post ty out.
  - let ty := statement_at Indexed t in GzipShadow.read_post ty out.
Defined.
Definition initial (way : route) (t : caller) : machine_state.
Proof.
  destruct way.
  - let ty := statement_at Regular t in GzipShadow.read_start ty.
  - let ty := statement_at Indexed t in GzipShadow.read_start ty.
Defined.

Definition client (t : caller) :=
  A.aclientA AInstanceFSA.AI_SA (A.arm_ctxA (arm t) (base t)) (A.winArmSA (arm t) (base t)).
Definition machine (way : route) : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DASImg.psegsAS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AProto.fstepS
    resv world range process (initial way) memory
    (fun t (p : program) => p GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL (stream t)))
    (fun t => read (stream t) (Z.to_N (selector t) =? 0)%N)
    client (fun _ _ => False) (pre way) (post way) _).
  intros t [[[[[value g] d] st] rng] ms] H. destruct way.
  all: hnf in H; cbn [fst snd] in H; Operation.expose_memory H ms;
    apply Preserve.preserve; intros a Range Client _;
    match goal with K : A.presFA _ _ _ _ _ |- _ => exact (proj1 (K a Range Client)) end.
Defined.

Definition index_ok way := Slot.bounded (machine way) (fun t : caller => index t).

Lemma bounded way (t : caller) : pre way t -> index_ok way t.
Proof. intro H. destruct way; Slot.bound H. Qed.

Definition image (way : route) : layout.
Proof.
  refine (Slot.connect handle (machine way) (fun t : caller => index t) (fun t : caller => ptr t)
    (fun out => snd (fst (fst (fst (fst out))))) DASImg.psegsAS _ _).
  - intros t H. destruct way; Slot.from_entry H SlotAsan.lookup.
  - intros t [[[[[value g] d] st] rng] ms] Bound H.
    destruct way; Slot.from_return H ms Bound SlotAsan.lookup.
Defined.

Theorem lift way : native way -> contract (image way).
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  apply (Remember.lift (machine way) (index_ok way) model t (bounded way t Valid)).
  destruct way;
    let args := arguments_of t in GzipShadow.specialize_at Run args Valid.
Qed.

Theorem lower way : contract (image way) -> native way.
Proof.
  intro H.
  pose (Call := fun t P => Remember.lower (machine way) (index_ok way) model t
    (Ports.lower _ _ H t P)).
  destruct way; intros until fc;
    pose (t := @here A.actxA F FB R d s m c sv idx e g p bit ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc);
    pack_premises ltac:(fun facts => exact (Call t facts)).
Qed.
End Adapter.
