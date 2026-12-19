(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Spec.

Definition result := (Z * list Z * gzst)%type.
Definition program := ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS result.
Definition layout := @GzipState.Spec.layout gzst program (fun g => g).
Definition ports := @GzipState.Spec.ports gzst program (fun g => g).
