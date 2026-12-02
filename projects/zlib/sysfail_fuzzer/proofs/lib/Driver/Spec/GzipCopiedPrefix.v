(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
Local Open Scope Z_scope.

Lemma append m dest used k xs a :
  0<=dest -> 0<=used -> dest+used+Z.of_nat k<=2^64 ->
  length xs=k -> a=wa (dest+used) -> MemRel.mapped m dest used ->
  MemRel.mapped (write_to_mem m a xs) dest (used+Z.of_nat k).
Proof.
  intros low prior bound width -> part x hx. rewrite write_to_mem_spec by lia.
  rewrite width. destruct (Z.leb_spec0 (dest+used) (bv_unsigned x));
    destruct (Z.ltb_spec0 (bv_unsigned x) (dest+used+Z.of_nat k)); cbn [andb].
  1: intros absent; apply nth_error_None in absent;lia.
  all: apply part;lia.
Qed.
