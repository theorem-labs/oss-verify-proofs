(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Binders Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Resource Conditional Factor Granular.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipOpen Require Spec Site Strings Inner.
Local Open Scope Z_scope.

Ltac inputs valid segs memory first third path bits access :=
  refine (Conditional.iff_resource (Strings.read_both segs memory (bv_unsigned first)
    (bv_unsigned third) (Spec.Path path) bits (Resource.access access)) _);
  lazymatch goal with |- Factor.factor _ ?Y => change (Factor.factor valid Y) end.

Module Direct.
Import Site.DirectSite.
Ltac specialize_entry native t :=
  let s := constr:(r t) in
  let args := constr:((s,mem s,process t,world t,blocks t,owned t,name t,mode t,fd t,low t,budget t)) in
  at_arguments native args.

Ltac enter proof :=
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
    m st d LB LBL path bits handle lo B;
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ proof (here rs st d LB LBL path handle bits lo B) facts))).
End Direct.

Module Checked.
Import Site.ShadowSite.
Ltac specialize_entry native t :=
  let s := constr:(r t) in
  let args := constr:((depth t,ticks t,arena t,range t,mem s,process t,world t,
    blocks t,owned t,frames t,low t,budget t,name t,mode t,pid t,base t,capacity t,
    cls t,slot t,room t,x1 s,x2 s,x3 s,x4 s,x5 s,x6 s,x7 s,x8 s,x9 s,x10 s,fd t,
    x11 s,x12 s,x13 s,x14 s,x15 s,x16 s,x17 s,x18 s,x19 s,x20 s,x21 s,x22 s,
    x23 s,x24 s,x25 s,x26 s,x27 s,x28 s,x29 s,x30 s,x31 s,fr s,fc s)) in
  let ty := at_arguments native args in eval cbv zeta in ty.

Ltac enter proof :=
  intros D T L R m st d lb lbl fk lo B path bits id origin cap c slot0 size
    ra sp gp tp t0 t1 t2 s0 s1 a0 handle a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc;
  cbv zeta;
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower _ _ proof (@here _ _ D T L R rs st d lb lbl fk
        id origin cap c slot0 size path handle bits lo B) facts))).
End Checked.
