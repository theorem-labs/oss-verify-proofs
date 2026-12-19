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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked Ports Remember.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Slot SlotCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Import Site.
Module A := ArmStmtSAU.
Section Adapter.
Context {rc : runConstT}.
Variable resv : list (Z * Z).
Variable cases : Z -> GzStateS.gzst -> Prop.
Definition native := DriverAstrUngetcSiteAU.call resv cases.

#[local] Abbreviation caller := (@entry A.actxA unit).
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Ltac tail_args t first :=
  constr:((first,process t,memory t,cells t,saved t,
    index t,slot t,stream t,ptr t,selector t,tmp0 t,tmp1 t,tmp2 t,
    arg2 t,arg3 t,arg4 t,arg5 t,arg6 t,arg7 t,sv8 t,sv9 t,sv10 t,
    tmp3 t,tmp4 t,tmp5 t,tmp6 t,floats t,control t)).

Ltac arguments_of t :=
  let first := constr:((arm t,base t,range t,world t)) in tail_args t first.
Ltac statement_at t :=
  let args := arguments_of t in at_arguments native args.

Definition pre (t : caller) : Prop.
Proof. let ty := statement_at t in read_pre ty. Defined.
Definition post (t : caller) (out : @response result) : Prop.
Proof. let ty := statement_at t in GzipShadow.read_post ty out. Defined.
Definition initial (t : caller) : machine_state.
Proof. let ty := statement_at t in GzipShadow.read_start ty. Defined.

Definition client (t : caller) :=
  A.aclientA AInstanceFSAU.AI_SA (A.arm_ctxA (arm t) (base t)) (A.winArmSAU (arm t) (base t)).
Definition machine : Hooked.layout request program.
Proof.
  refine (GzipShadow.image DAUSImg.psegsAUS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AProto.fstepS
    resv world range process initial memory
    (fun t (p : program) => p GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL (stream t)))
    (fun t => push (stream t) (selector t)) client (fun _ _ => False) pre post _).
  intros t [[[[[value g] d] st] rng] ms] H.
  hnf in H. cbn [fst snd] in H. Operation.expose_memory H ms.
  apply Preserve.preserve. intros a Range Client _.
  match goal with K : A.presFA _ _ _ _ _ |- _ => exact (proj1 (K a Range Client)) end.
Defined.

Definition index_ok := Slot.bounded machine (fun t : caller => index t).

Lemma bounded (t : caller) : pre t -> index_ok t.
Proof. intro H. Slot.bound H. Qed.

Definition image : layout.
Proof.
  refine (Slot.connect handle machine (fun t : caller => index t) (fun t : caller => ptr t)
    (fun out => snd (fst (fst (fst (fst out))))) DAUSImg.psegsAUS _ _).
  - intros t H. Slot.from_entry H (SlotCombined.lookup true).
  - intros t [[[[[value g] d] st] rng] ms] Bound H.
    Slot.from_return H ms Bound (SlotCombined.lookup true).
Defined.

Theorem lift : native -> contract image.
Proof.
  intro Run. apply Ports.lift. intros t Valid.
  apply (Remember.lift machine index_ok model t (bounded t Valid)).
  let args := arguments_of t in GzipShadow.specialize_at Run args Valid.
Qed.

Definition from_state (d : DS) : Prop.
Proof.
  let ty := eval hnf in native in
  lazymatch ty with forall F FB R dx, @?rest F FB R dx =>
    exact (forall F FB R dx, DState.d_t dx = DState.d_t d ->
      DState.d_h dx = DState.d_h d -> rest F FB R dx)
  end.
Defined.
Definition pin (d : DS) (t : caller) :=
  DState.d_t (world t) = DState.d_t d /\ DState.d_h (world t) = DState.d_h d.
Definition selected d := GzipState.Spec.restrict handle image (pin d).

Theorem verify d : from_state d -> contract (selected d).
Proof.
  intro Run. apply Ports.lift. intros t [[State Handles] Valid].
  apply (Remember.lift machine index_ok model t (bounded t Valid)).
  let first := constr:((arm t,base t,range t,world t,State,Handles)) in
  let args := tail_args t first in GzipShadow.specialize_at Run args Valid.
Qed.

Theorem lower origin : contract (selected origin) -> from_state origin.
Proof.
  intros H F FB R d State Handles. intros until fc.
  pose (t := @here A.actxA unit F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7
    s8 s9 s10 tt t3 t4 t5 t6 fr fc).
  pack_premises ltac:(fun facts =>
    exact (Remember.lower machine index_ok model t
      (Ports.lower _ _ H t (conj (conj State Handles) facts)))).
Qed.
End Adapter.
