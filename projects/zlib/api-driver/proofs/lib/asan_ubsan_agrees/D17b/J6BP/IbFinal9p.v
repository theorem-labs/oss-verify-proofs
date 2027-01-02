(* ZIB_P, P-TOP closed (g-residue): IbFinal8p.inf_back_P3 with its last premise, DIST, discharged by unit-d's
   IbA_Dist13p.dist_arm (over        's IbA_Dist9p.ds_dec). No Section hypothesis is left: only the run constants rc,
   as in IbFinal6p. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiBackStmtDP ZiBackRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require IbA_Dist13p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbFinal8p.

Section Final9.
  Context {rc : runConstT}.

  Theorem inf_back_P_ok : ZiBackStmtDP.inflateBack_stmtP ZiBackRepP.brep_infP.
  Proof. exact (@inf_back_P3 rc (fun fx v C => @IbA_Dist13p.dist_arm fx v C)). Qed.
End Final9.
