(* reac-pw/fuzz_rate image A: About of lib/A/AD2o.v ASAN_T_closed, one top in this file
   (split off from lib/A/AuditRateClose.v). *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.A Require AD2o.
Local Open Scope Z_scope.
About AD2o.ASAN_T_closed.
