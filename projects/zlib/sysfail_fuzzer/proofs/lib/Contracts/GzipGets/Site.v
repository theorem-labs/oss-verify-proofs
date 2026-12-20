(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.

Record entry {Arm : Type} := here {
  arm : Arm; base : Z; range : footprint;
  before : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  process : PStateA; memory : heap; cells : VmCells.vmc; saved : list word;
  index : N; slot : DslState.handle DslZlibS.zobj; stream : GzStateS.gzst; ptr : Z;
  length_arg : N; control : bv 32; machine : machine_state
}.

Ltac arguments_of t :=
  constr:((arm t,base t,range t,before t,world t,process t,memory t,cells t,saved t,
    index t,slot t,stream t,ptr t,length_arg t,control t,machine t)).
