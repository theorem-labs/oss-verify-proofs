(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_diStmtS.
Import ListNotations.
Local Open Scope Z_scope.
Definition ZC_DMALLOCS : list Z :=
  [A_diStmtS.A_DI_RA_S; A_diStmtS.A_DI_RA_W; A_diStmtS.A_DI_RA_P; A_diStmtS.A_DI_RA_H; A_diStmtS.A_DI_RA_B].
