(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial Binders.

Module DirectSite.
Record entry := here {
  r : registers;
  process : PState;
  world : DState.dstate bptr DslZlibS.zt DslZlibS.zobj; blocks : list block; owned : list block;
  ptr : Z; stream : GzStateS.gzst; buffer : Z; width : Z; number : Z; bytes : list Z; low : Z; budget : Z
}.

Ltac signature_at native t :=
  let s := constr:(r t) in
  let args := constr:((
    s,mem s,process t,world t,blocks t,owned t,
    ptr t,stream t,buffer t,width t,number t,bytes t,low t,budget t)) in
  let ty := at_arguments native args in eval cbv zeta in ty.
End DirectSite.

Module ShadowSite.
Record entry {Layout Frame : Type} := here {
  arena : Layout; range : footprint;
  r : registers;
  process : PStateA;
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  blocks : list (AsanCtrl.aptr * Z * Z); owned : list (AsanCtrl.aptr * Z * Z);
  frames : list Frame;
  ptr : Z; stream : GzStateS.gzst; buffer : Z; width : Z; number : Z; bytes : list Z; low : Z; budget : Z
}.

Ltac signature_at native t :=
  let s := constr:(r t) in
  let args := constr:((
    s,mem s,arena t,range t,process t,world t,blocks t,owned t,
    frames t,
    ptr t,stream t,buffer t,width t,number t,bytes t,low t,budget t)) in
  let ty := at_arguments native args in eval cbv zeta in ty.
End ShadowSite.
