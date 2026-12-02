(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface RMalloc_ifaceP GzHeapRdLaws.
Open Scope Z_scope.

Section GzRheapAl16P.
  Context {rc : runConstT}.

  Lemma gz_rheap_al16P :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzHeapRdLaws.GZ_RHEAP_AL16
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RHEAP.
  Proof using rc.
    intros s L m k H I.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof s L m k H I) as (_ & A16 & _).
    exact A16.
  Qed.
End GzRheapAl16P.
