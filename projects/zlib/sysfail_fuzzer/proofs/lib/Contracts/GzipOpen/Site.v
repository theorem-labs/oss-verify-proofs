(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders.

Module DirectSite.
Record entry := here {
  r : registers;
  process : PState;
  world : DState.dstate bptr DslZlibS.zt DslZlibS.zobj; blocks : list block; owned : list block;
  name : list Z; fd : Z; mode : list Z; low : Z; budget : Z
}.

Ltac path_at native t :=
  let s := constr:(r t) in
  let args := constr:((s,mem s,process t,world t,blocks t,owned t,name t,mode t,low t,budget t)) in
  at_arguments native args.

Ltac fd_at native t :=
  let s := constr:(r t) in
  let args := constr:((s,mem s,process t,world t,blocks t,owned t,mode t,fd t,low t,budget t)) in
  at_arguments native args.
End DirectSite.

Module ShadowSite.
Record entry {Layout Frame : Type} := here {
  depth : Z; ticks : Z; arena : Layout; range : footprint;
  r : registers;
  process : PStateA;
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  blocks : list (AsanCtrl.aptr * Z * Z); owned : list (AsanCtrl.aptr * Z * Z);
  frames : list Frame;
  pid : AsanCtrl.aptr; base : Z; capacity : Z; cls : Z; slot : Z; room : Z;
  name : list Z; fd : Z; mode : list Z; low : Z; budget : Z
}.

Ltac path_at native t :=
  let s := constr:(r t) in
  let args := constr:((depth t,ticks t,arena t,range t,mem s,process t,world t,
    blocks t,owned t,frames t,low t,budget t,name t,mode t,pid t,base t,capacity t,
    cls t,slot t,room t,s)) in
  at_arguments native args.

Ltac fd_at native t :=
  let s := constr:(r t) in
  let args := constr:((depth t,ticks t,arena t,range t,mem s,process t,world t,
    blocks t,owned t,frames t,low t,budget t,fd t,mode t,
    x1 s,x2 s,x3 s,x4 s,x8 s,x9 s,x18 s,x19 s,x20 s,x21 s,x22 s,x23 s,x24 s,
    x25 s,x26 s,x27 s,x10 s,x11 s,fr s,fc s,cls t,slot t,room t,
    x5 s,x6 s,x7 s,x12 s,x13 s,x14 s,x15 s,x16 s,x17 s,x28 s,x29 s,x30 s,x31 s)) in
  at_arguments native args.
End ShadowSite.
