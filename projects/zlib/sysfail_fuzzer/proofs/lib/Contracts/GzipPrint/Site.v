(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.

Inductive convention := packed | variadic.

Module DirectSite.
Record entry := here {
  r : registers;
  process : PState;
  world : DState.dstate bptr DslZlibS.zt DslZlibS.zobj; blocks : list block; owned : list block;
  ptr : Z; stream : GzStateS.gzst; low : Z; budget : Z;
  address : Z; area : Z; text : list Z; slots : list word; arguments : list Printf_model.parg;
  parts : list (list Z); size : Z; cookie : word
}.

Ltac signature_at native t :=
  let s := constr:(r t) in
  let args := constr:((
    s,mem s,process t,world t,blocks t,owned t,
    ptr t,stream t,low t,budget t,address t,text t,arguments t,parts t,size t,cookie t)) in
  at_arguments native args.

Ltac packed_at native t :=
  let s := constr:(r t) in
  let args := constr:((
    s,mem s,process t,world t,blocks t,owned t,
    ptr t,stream t,low t,budget t,address t,area t,text t,slots t,arguments t,parts t,size t,cookie t)) in
  at_arguments native args.
End DirectSite.

Module ShadowSite.
Record entry {Layout Frame : Type} := here {
  arena : Layout; range : footprint;
  r : registers;
  process : PStateA;
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  blocks : list (AsanCtrl.aptr * Z * Z); owned : list (AsanCtrl.aptr * Z * Z);
  frames : list Frame;
  ptr : Z; stream : GzStateS.gzst; low : Z; budget : Z;
  address : Z; area : Z; text : list Z; slots : list word; arguments : list Printf_model.parg;
  parts : list (list Z); size : Z; cookie : word
}.

Ltac signature_at native t :=
  let s := constr:(r t) in
  let args := constr:((
    s,mem s,arena t,range t,process t,world t,blocks t,owned t,
    frames t,
    ptr t,stream t,low t,budget t,address t,text t,arguments t,parts t,size t,cookie t)) in
  at_arguments native args.

Ltac packed_at native t :=
  let s := constr:(r t) in
  let args := constr:((
    s,mem s,arena t,range t,process t,world t,blocks t,owned t,
    frames t,
    ptr t,stream t,low t,budget t,address t,area t,text t,slots t,arguments t,parts t,size t,cookie t)) in
  at_arguments native args.
(* Both calls may allocate a fresh gzip buffer. The old handle and the
   returned heap delimit the two stream footprints excluded from the frame. *)
Ltac keep_stream handle call H ms :=
  hnf in H; cbn [fst snd] in H;
  Operation.expose_memory H ms; apply Preserve.preserve;
  let a := fresh "a" in let range := fresh "range" in let client := fresh "client" in
  let outside := fresh "outside" in intros a range client outside;
  match goal with Own : context [handle], K : context [call] |- _ =>
    destruct (proj1 K) as (_ & _ & _ & _ & Heap & _ & Keep & _);
    refine (proj1 (Keep a range client _)); intros [[Old | New] | Sys]; apply outside;
    [left; left; exact Old|left; right; do 6 eexists; exact (conj Heap (conj (proj2 Own) New))|right; exact Sys]
  end.
End ShadowSite.
