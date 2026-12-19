(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Premises.

Record entry {Arm : Type} := here {
  arm : Arm; base : Z; range : footprint;
  world : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj;
  process : PStateA; memory : heap; cells : VmCells.vmc; saved : list word;
  index : N; slot : DslState.handle DslZlibS.zobj; stream : GzStateS.gzst; ptr : Z;
  overflowed : bool; width : Z; number : Z;
  arg4 : word; arg5 : word; arg6 : word; arg7 : word; rr : word; re : word;
  tmp0 : word; tmp1 : word; tmp2 : word;
  tmp3 : word; tmp4 : word; tmp5 : word; tmp6 : word;
  floats : bvmap 5 word; control : bv 32
}.

Ltac arguments_of t :=
  constr:((arm t,base t,range t,world t,process t,memory t,cells t,saved t,
    index t,slot t,stream t,ptr t,overflowed t,width t,number t,
    arg4 t,arg5 t,arg6 t,arg7 t,rr t,re t,tmp0 t,tmp1 t,tmp2 t,
    tmp3 t,tmp4 t,tmp5 t,tmp6 t,floats t,control t)).

Ltac specialize_at run t valid :=
  let rec supply xs :=
    lazymatch xs with
    | (?prefix, ?x) => let f := supply prefix in constr:(f x)
    | ?x => constr:(run x)
    end in
  let args := arguments_of t in
  let proof := supply args in apply_premises proof valid.
