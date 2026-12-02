(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_flag_specA_r2 dsl_flag_specA_r2_proof dsl_u8_specA_r2_proof.

Theorem flag {rc:runConstT} : dsl_flag_specA_r2.dsl_flag_specA_r2_stmt.
Proof.
  apply dsl_flag_specA_r2_proof.dsl_flag_specA_r2_proof.
  exact dsl_u8_specA_r2_proof.dsl_u8_specA_r2_proof.
Qed.
