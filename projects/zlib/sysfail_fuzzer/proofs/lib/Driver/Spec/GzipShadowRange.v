(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Local Open Scope Z_scope.

Definition hull {Block : Type} upper segs (shadow : Z -> Z)
    (glob : (word -> option byte) -> Prop) (client : list Block -> Z -> Z -> Prop) a n :=
  a < upper -> a+n <= upper /\
  forall x, 64*(a/64) <= x < 64*((a+n+63)/64) ->
    (forall blocks sp, client blocks sp (shadow x)) \/
    (forall m, glob m -> Mem.wr_at segs m (shadow x) 1).
