(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require ModelAgreement SanitizedDispatch ReadArms ReadFetch WriteFetch ReadHandles.

Section SanitizedModel.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).

  Definition steps := SanitizedDispatch.steps_related resv
    (ReadHandles.read_bridge resv) (ReadFetch.fread_bridge resv)
    (ReadFetch.getc_bridge resv) (ReadHandles.ungetc_bridge resv)
    (ReadFetch.gets_bridge resv) (WriteFetch.write_bridge resv) (WriteFetch.fwrite_bridge resv)
    (ReadFetch.flush_bridge resv) (ReadArms.direct_bridge resv).

  Definition mains_agree := ModelAgreement.mains_agree resv steps.
End SanitizedModel.
