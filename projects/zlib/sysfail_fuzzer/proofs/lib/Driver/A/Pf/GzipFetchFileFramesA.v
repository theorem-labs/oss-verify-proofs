(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchCallerFrameA.
Module Nested := GzipFetchCallerFrameA.
Inductive layout := nested (kind:Nested.caller) | public.
Definition size frame := match frame with nested kind => Nested.size kind | public => 0 end.
Definition gz_read := nested Nested.gz_read.
Definition gzgets := nested Nested.gzgets.
Definition fetch_depth frame := size frame+208+4144.
Lemma size_ok frame : 0<=size frame<=272 /\ size frame mod 16=0 /\
    (size frame+208) mod 16=0 /\ 272<=fetch_depth frame.
Proof. destruct frame as [[]|];cbv;intuition discriminate. Qed.

Definition saved caller p m R SP lo cells :=
  gz_blkA m p /\
  (rw_cells psegsAS m (SP + -size caller) cells /\ stk psegsAS m lo (SP + -size caller) /\ mem_inv psegsAS m /\
   GzRdOpsNrLeafPfA.nrl_geoA (size caller) SP lo /\ GzRdOpsNrLeafPfA.nrl_fpA R (size caller) SP) /\
  (p+248<=SP-size caller \/ SP<=p) /\ gz_fpA R p.
