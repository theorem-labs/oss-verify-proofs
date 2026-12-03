(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require P_arm_notePx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import anote_sitePxS.    

Theorem anote_sitePxS_proof {rc : runConstT} : anote_sitePxS_stmt.
Proof.
  intros zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp LRF LRV TW.
  apply (P_arm_notePx.anote_sitePx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp); assumption.
Qed.
