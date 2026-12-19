(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require
  Hooked Ports Factor Preserve Operation Resource Handle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Shadow GzipShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Allocator Require Import Spec.

Record site {Layout Block : Type} := here {
  arena : Layout; range : footprint;
  world : dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  process : PStateA; blocks : list Block; r : registers;
  stack : Z; low : Z; count : Z; width : Z; trace : list Z
}.

Definition input {L B} (t : @site L B) :=
  allocate (count t) (width t) (d_sched32 (world t)) (d_alloc_n (world t)).
Definition result := @Hook.Shadow.response (option (N * (Z -> Z))).
Definition select (n : Z) (hk : ZHooksS.gzhooks ZHooksS.zgS) := ZHooksS.gh_malloc hk n.

Ltac signature_at native t :=
  let s := constr:(r t) in
  at_arguments native (arena t,range t,world t,process t,blocks t,mem s,
    x1 s,x3 s,x5 s,x6 s,x7 s,x8 s,x9 s,x10 s,
    x13 s,x14 s,x15 s,x16 s,x17 s,x18 s,x19 s,x20 s,x21 s,x22 s,x23 s,x24 s,x25 s,
    x26 s,x27 s,x28 s,x29 s,x30 s,x31 s,fr s,fc s,stack t,low t,count t,width t,trace t).
Ltac expose H ms :=
  hnf in H; cbn [fst snd] in H;
  destruct H as [_ H]; Operation.expose_memory H ms.
Ltac frame keep :=
  intros t [[[[o d] st] rng] ms] H;
  expose H ms; apply Preserve.preserve; intros a B C D;
  match goal with R : context [keep] |- _ => exact (proj1 (R a B C D)) end.
Ltac supply valid :=
  intro t;
  cbn [Hooked.valid Hooked.argument Hooked.memory GzipShadow.image input
    Resource.footprint Resource.own Resource.both Resource.payload Resource.watch
    schedule Handle.fields words counter mask holds emp];
  unfold valid, VmRepA.aef_cells; Factor.gather.
Ltac recover :=
  cbv zeta; intros t [[[[o d] st] rng] ms] H; expose H ms;
  subst d; match goal with R : context [@VmRepA.aef_cells] |- _ => exact (proj1 (proj2 R)) end.
Ltac invoke contract layout block l rng d s lb sp lo n w tr :=
  pack_premises ltac:(fun facts =>
    with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ contract (@here layout block l rng d s lb rs sp lo n w tr) facts))).
