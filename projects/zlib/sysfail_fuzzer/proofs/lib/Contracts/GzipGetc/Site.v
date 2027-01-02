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
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  process : PStateA; memory : heap; cells : VmCells.vmc; saved : list word;
  index : N; slot : DslState.handle DslZlibS.zobj; stream : GzStateS.gzst; ptr : Z; selector : Z; ret : word;
  tmp0 : word; tmp1 : word; tmp2 : word;
  arg0 : word; arg1 : word; arg2 : word; arg3 : word; arg4 : word; arg5 : word; arg6 : word; arg7 : word;
  sv7 : word; sv8 : word; sv9 : word; sv10 : word; sv11 : word;
  tmp3 : word; tmp4 : word; tmp5 : word; tmp6 : word;
  floats : bvmap 5 word; control : bv 32
}.

Ltac arguments_of t :=
  constr:((arm t,base t,range t,world t,process t,memory t,cells t,saved t,
    index t,slot t,stream t,ptr t,selector t,ret t,tmp0 t,tmp1 t,tmp2 t,
    arg0 t,arg1 t,arg2 t,arg3 t,arg4 t,arg5 t,arg6 t,arg7 t,sv7 t,sv8 t,sv9 t,sv10 t,sv11 t,
    tmp3 t,tmp4 t,tmp5 t,tmp6 t,floats t,control t)).
