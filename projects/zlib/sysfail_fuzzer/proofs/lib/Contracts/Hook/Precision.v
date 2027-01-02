(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.

(* The driver preserves errno and knows that brk has been tried. The
   library admits either initial state and an arbitrary returned errno. *)
Definition active (st : PState) :=
  Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried.
Definition required (precise : bool) (st : PState) :=
  if precise then active st else True.
Definition errno_result {A} (precise : bool) (before : A) (P : A -> Prop) :=
  if precise then P before else exists after, P after.
Definition after_break (precise : bool) (st : PState) (P : Prop) :=
  if precise then active st /\ P else P.
