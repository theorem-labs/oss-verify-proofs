(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZliftBremsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookInitOracleAU GzipLookInitLiftAU.
Local Open Scope Z_scope.
Module L:=GzipLookInitLiftAU.
Local Notation answer:=GzipLookInitOracleAU.answer.
Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition permits (d:DS):=forall j,0<=j<3 ->
  DslState.aef_bit (d_sched32 d) (DslState.sched_ext (d_cfg d)) (d_alloc_n d+j)=false.

Lemma grants d d1 d2 lib lib1 lib2 m1 m2 n1 n2 ri ro i o :
  0<=d_alloc_n d -> d_alloc_n d+2<2^31 -> permits d -> ri=answer d -> ro=answer d1 ->
  GzMallocCalleeSAU.malloc_resA n1 d lib ri i d1 lib1 m1 ->
  GzMallocCalleeSAU.malloc_resA n2 d1 lib1 ro o d2 lib2 m2 ->
  exists bi fi bo fo,ri=Some (bi,fi) /\ ro=Some (bo,fo) /\ L.denied d2=false /\
    DslZlibS.zt_sys (d_t d2)=DslZlibS.zt_sys (d_t d).
Proof.
  intros nonnegative room granted -> -> first second.
  pose proof (granted 0 ltac:(lia)) as b0;rewrite Z.add_0_r in b0.
  unfold answer,L.denied in first. rewrite b0 in first.
  destruct first as (_ & _ & _ & _ & obj & _ & _ & _ & _ & d1_eq & _).
  assert (n1':d_alloc_n d1=d_alloc_n d+1) by (rewrite d1_eq;cbn [d_alloc_n sd_alloc_n];apply ZliftBremsS.m32_small;lia).
  assert (denied1:L.denied d1=false).
  { unfold L.denied;rewrite n1',d1_eq;apply granted;lia. }
  unfold answer in second;rewrite denied1 in second.
  destruct second as (_ & _ & _ & _ & obj2 & _ & _ & _ & _ & d2_eq & _).
  assert (n2':d_alloc_n d2=d_alloc_n d+2) by (rewrite d2_eq;cbn [d_alloc_n sd_alloc_n];rewrite n1',ZliftBremsS.m32_small by lia;lia).
  unfold answer;change (L.denied d=false) in b0;rewrite b0,denied1;do 4 eexists.
  split;[reflexivity|]. split;[reflexivity|]. split;[unfold L.denied;rewrite n2',d2_eq,d1_eq;apply granted;lia|now rewrite d2_eq,d1_eq].
Qed.
