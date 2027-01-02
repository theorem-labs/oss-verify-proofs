(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzRdOpsNrLeafPfAU.
Local Open Scope Z_scope.
Inductive caller := gz_read | gzgets.
Definition size caller := match caller with gz_read=>240 | gzgets=>144 end.
Definition fetch_depth caller := size caller+208+4144.
Lemma size_ok caller : 0<size caller<=272 /\ size caller mod 16=0 /\
    (size caller+208) mod 16=0 /\ 272<=fetch_depth caller.
Proof. destruct caller;cbv;intuition discriminate. Qed.

Definition saved caller p m R SP lo cells :=
  gz_blkA m p /\
  (rw_cells psegsAUS m (SP + -size caller) cells /\ stk psegsAUS m lo (SP + -size caller) /\ mem_inv psegsAUS m /\
   GzRdOpsNrLeafPfAU.nrl_geoA (size caller) SP lo /\ GzRdOpsNrLeafPfAU.nrl_fpA R (size caller) SP) /\
  (p+248<=SP-size caller \/ SP<=p) /\ gz_fpA R p.
