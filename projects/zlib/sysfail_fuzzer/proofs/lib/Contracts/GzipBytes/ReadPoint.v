(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Factor Handle Resource Ports Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Shadow GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec Fields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBytes Require Import Spec.

(* An ASan call site fixes the entry registers and stack before the read. *)
Section Point.
Context {rc : runConstT}.
Variable segs : list Segment.
Variable advance : node -> resp -> footprint -> footprint -> Prop.
Variable resv : list (Z * Z).
Variable d : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj.
Variable R : footprint.
Variable st : PStateA.
Variable first : machine_state.
Variable m : heap.
Variable p : Z.
Variable g : GzStateS.gzst.
Variable client writes : Z -> Prop.
Variable valid : Prop.
Variable returns : @Shadow.response result -> Prop.
Hypothesis keep : forall out, returns out ->
  modifies (Preserve.footprint client writes) m (ms_mem (snd out)).
Hypothesis start : Factor.factor valid
  (holds (Resource.footprint (Resource.Build_resource
    (GzipState.Spec.fields segs p g) (Handle.checked segs p 248))) m).
Hypothesis finish : forall r, returns r ->
  holds (GzipState.Spec.fields segs p (snd (fst (fst (fst (fst r)))))) (ms_mem (snd r)).

Definition image : layout :=
  GzipState.Spec.bind (fun g => g)
    (GzipShadow.image segs advance resv (fun _ : unit => d) (fun _ => R) (fun _ => st)
      (fun _ => first) (fun _ => m) (fun _ (prog : program) => prog) (fun _ => g)
      (fun _ => client) (fun _ => writes) (fun _ => valid) (fun _ => returns) (fun _ => keep))
    segs (fun _ => p) (fun _ => Handle.checked segs p 248)
    (fun r => snd (fst (fst (fst (fst r))))) (fun _ => start) (fun _ => finish).
End Point.

Ltac pre provider :=
  let ty := type of provider in read_pre ty.
Ltac post provider r :=
  let ty := type of provider in GzipShadow.read_post ty r.
Ltac expose result :=
  let H := fresh in let ms := fresh in
  intros [[[[[[? ?] ?] ?] ?] ?] ms] H;
  hnf in H; cbn [fst snd] in H; destruct H as [H _];
  unfold result in H; Operation.expose_memory H ms.
Ltac preserved post :=
  apply Preserve.preserve; intros a Range Client Outside;
  match goal with K : context [post] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & _ & _ & Keep & _);
    exact (proj1 (Keep a Range Client Outside))
  end.
Ltac prove provider :=
  apply Ports.lift; let Valid := fresh in intros [] Valid;
  let Run := fresh in pose proof provider as Run; apply_premises Run Valid.
Ltac invoke proof :=
  pack_premises ltac:(fun facts => exact (Ports.lower _ _ proof tt facts)).
