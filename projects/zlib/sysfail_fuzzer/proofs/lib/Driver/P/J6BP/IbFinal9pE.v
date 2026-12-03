(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require IbA_Dist13p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6BP Require Import IbFinal8pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zib_libDPS.

Section Final9E.
  Context {rc : runConstT}.

  Theorem inf_back_P_okE : zib_libDPS.inflateBack_stmtS zib_libDPS.brep_infP.
  Proof. exact (@inf_back_P3E rc (fun fx v C => @IbA_Dist13p.dist_arm fx v C)). Qed.
End Final9E.
