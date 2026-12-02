(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import VmNoExit NoExitDrv SpineNoExit.
Open Scope Z_scope.

Lemma nx_z_serS : forall {St ptr : Type} get_so set_so zser_def zser_inf zser_gz zser_fd k p n,
  noexitD (@DslZlibDS.z_serS St ptr get_so set_so zser_def zser_inf zser_gz zser_fd k p n).
Proof.
  intros St ptr get_so set_so zser_def zser_inf zser_gz zser_fd k p n.
  unfold DslZlibDS.z_serS, DslPrimD.tget. nxD.
Qed.

Print Assumptions nx_z_serS.
