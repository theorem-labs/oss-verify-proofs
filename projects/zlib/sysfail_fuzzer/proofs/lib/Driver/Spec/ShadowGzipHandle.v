(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).

Definition store (slot : N) (n : Z) (g1 : gzst) (d : DS) : DS :=
  sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g1); h_n := n |}).

Definition pointers (c : vmc) : list Z := map (fun x : Z * Z * Z => snd (fst x)) (mv_h c).

Definition source (d : DS) (c : vmc) (slot : N) e (g : gzst) (pv : Z) : Prop :=
  0 < pv < 2^64 /\ (slot < 16)%N /\ 0 <= h_n e < 2^64
  /\ h_kind e = K_GZ /\ h_p e = Some (ZO_gz g)
  /\ nthN slot (d_h d) h_empty = e /\ nthN slot (pointers c) 0 = pv.
