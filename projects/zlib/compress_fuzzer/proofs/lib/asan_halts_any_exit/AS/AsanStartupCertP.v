(* SPDX-License-Identifier: MIT *)
(* AsanStartupCertP -- the parameters of AsanStartupCert.v's startup_cert, copied verbatim.
   Convertible to the originals by unfolding; the pieces use these.
   SPLIT mechanically from AsanStartupCert.v. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.AS Require Import AxSymExec3 AsanPlanCore AsanPlan AsanPlanSound AsanTablesA AsanPlanImages AsanInit AsanStartup StartupPlanAsan StartupHSAsan.
Import ListNotations. Import AX2. Import AP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition BFUEL : nat := 400048.
Definition KC0 : nat := 0.
Definition FUEL : nat := 3000.
Definition IT0 : itab := mk_itab_ranges ASEGS startup_plan_ranges.
Definition startup_shape : shape := (SHole 0).
