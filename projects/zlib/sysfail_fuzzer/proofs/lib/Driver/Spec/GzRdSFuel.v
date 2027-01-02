(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.



Definition GZ_RD_SFUEL (g : gzst) : nat := (GzReadM.GZ_RD_FUEL + 4 * Z.to_nat (gz_skip g))%nat.
