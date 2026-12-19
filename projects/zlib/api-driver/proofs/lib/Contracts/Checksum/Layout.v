(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Checksum Require Import Direct Spec.

(* Use the stack store and execution in the declaration. Neither the
   entry symbol nor the reserved stack space comes from the client. *)
Ltac derive rt stmt img trace start :=
  let ty := eval red in stmt in
  lazymatch ty with
  | context [trace ?ss (start _ ?pc _ _) _] =>
    lazymatch ty with
    | context [Z.sub _ ?k] => exact (Build_layout rt ss pc k img trace start)
    end
  end.

Ltac connect_wide proof :=
  apply lift_for; [vm_compute; discriminate|];
  intros r m ro ret top a p v len R1 Ret R2 R10 R11 R12 V E A P B S Ok D Img Read;
  change (v = len) in E; subst len;
  exact (proof r m ro ret top a p v R1 Ret R2 R10 R11 R12 A P (proj1 V) B S Ok D Img Read).

Ltac restore result :=
  let run := fresh "Run" in
  let val := fresh "Value" in
  let keep := fresh "Keep" in
  let frame := fresh "Frame" in
  destruct result as (r' & n & run & val & keep & frame & _);
  exists r', n; exact (conj run (conj val (conj keep frame))).

Ltac unpack proof :=
  intros r m ro ret top a p v len R1 Ret R2 R10 R11 R12 V Len A P Bound Stack Ok Dis Img Read;
  let h := constr:(lower_for _ Narrow false _ proof r m ro ret top a p v len
    R1 Ret R2 R10 R11 R12 V Len A P Bound Stack Ok Dis Img Read) in
  restore h.

Ltac unpack_wide proof :=
  intros r m ro ret top a p len R1 Ret R2 R10 R11 R12 A P N B S Ok D Img Read;
  let h := constr:(lower_for _ Wide false _ proof r m ro ret top a p len len
    R1 Ret R2 R10 R11 R12 ltac:(lia) eq_refl A P B S Ok D Img Read) in
  restore h.
